import Idb.Tx
import Idb.Data
/-! # Databases, connections and upgrades

Transcribes "Opening a database connection", "Closing a database connection", "Deleting a database", "Upgrading a
database", "Aborting an upgrade transaction", "Connection queues" and `databases()` of w3c/IndexedDB `index.bs`
(30 Oct 2026). The transactions themselves are those of `Idb.Tx`: `State.w` is a `Tx.World` whose own small stores
are unused, and `lift` runs one of that file's functions on it.

`advance` is one "in parallel" step of the request at the head of a connection queue: each "wait until" of the
text is a `Stage`. Every `Task` is one "queue a database task", on one FIFO queue shared with the transactions.

Deviations from the text. Those with a flag in `Opts` can be switched back to the literal reading.
* `serial`: "upgrade a database" sets the open request's processed flag before `upgradeneeded`. The next request in
  the connection queue waits only for that flag, so literally it goes ahead during the upgrade. The section
  "Connection queues" says that each request "must run to completion" first; that is what `serial` does.
* `dropNew`: aborting the upgrade that created a database leaves it behind with version 0. Then `open(name)`
  without a version gives a connection of version 0 and no upgrade. With `dropNew` the database is removed
  when the open request fails. (Removing it during the abort would be too early: WPT expects `createObjectStore()`
  right after `abort()` to find the database's upgrade transaction.)
* `committedOnly`: "upgrade a database" sets the database's version before `upgradeneeded`, and `databases()` reads it, so
  literally `databases()` shows an upgrade that may still abort. WPT (`get-databases.any.js`) wants the version from
  before the upgrade, and a database that is being created left out.
* `abortFails`: "If request's error is set" (step 10.8 of opening): nothing sets that error when the upgrade aborts
  (w3c/IndexedDB#473). It is read as "if the upgrade transaction was aborted"; otherwise an aborted upgrade would open successfully.
* The lifetime section's automatic commit must not apply to an upgrade transaction before its `upgradeneeded` event
  has fired, although it is inactive and has no requests by then. `TxInfo.fired` records that.
* "Forced" closing, storage errors and quota aren't modelled. There is one storage key. -/
namespace Idb.Conn
open Idb

abbrev Name := List Nat          -- UTF-16 code units

/-- An index as script sees it. `keyPath` is a number that stands for a key path; only JS can evaluate one. -/
structure IndexMeta where
  id : Nat
  name : Name
  keyPath : Nat
  unique : Bool
  multi : Bool
  deleted : Bool := false
  deriving Repr, Inhabited

/-- An object store as script sees it, or an object store handle: then `indexes` is its index set. -/
structure StoreMeta where
  id : Nat
  name : Name
  keyPath : Nat                  -- 0: none, so the store uses out-of-line keys
  auto : Bool
  deleted : Bool := false
  indexes : List IndexMeta := []
  deriving Repr, Inhabited

/-- The records of a store. `indexes` gives the id and key path of each index in `data.indexes`. Creating and deleting
indexes and stores happens at once in the `StoreMeta`s, but in request order here. -/
structure Table where
  id : Nat
  indexes : List (Nat × Nat) := []
  data : Data.Store := {}
  deriving Repr, Inhabited

structure Database where
  id : Nat
  name : Name
  version : Nat := 0
  upgradeTx : Option Nat := none
  stores : List StoreMeta := []
  tables : List Table := []
  deriving Repr, Inhabited

structure Connection where
  id : Nat
  db : Nat
  version : Nat
  closePending : Bool := false
  stores : List StoreMeta        -- "object store set"
  deriving Repr, Inhabited

inductive Mode | readonly | readwrite | versionchange
  deriving Repr, DecidableEq, Inhabited

/-- What `Idb.Tx` doesn't know about a transaction. -/
structure TxInfo where
  id : Nat
  conn : Nat
  db : Nat
  mode : Mode
  scope : List Nat
  before : Option Database := none  -- the database when the transaction started; immutable, so undoing is easy
  fired : Bool := true              -- `upgradeneeded` has been dispatched
  handles : List StoreMeta := []    -- upgrade transactions: every handle, those of deleted stores too
  deriving Repr, Inhabited

inductive Stage
  | queued
  | firing (left : Nat)      -- versionchange events that are still to be fired
  | closing                  -- waiting for the other connections to close
  | upgrading (tx : Nat) (aborted : Bool)
  deriving Repr, Inhabited

structure OpenReq where
  id : Nat
  name : Name
  delete : Bool
  version : Option Nat
  stage : Stage := .queued
  conn : Nat := 0            -- the new connection
  others : List Nat := []    -- "openConnections"
  deriving Repr, Inhabited

inductive Task
  | tx (t : Tx.Task)
  | versionchange (req conn old : Nat) (new : Option Nat)
  | blocked (req old : Nat) (new : Option Nat)
  | upgradeneeded (req conn tx old new : Nat)
  | opened (req conn : Nat)
  | openFailed (req : Nat) (error : String)
  | deleted (req old : Nat)
  | databases (promise : Nat) (dbs : List (Name × Nat))
  | abortWith (t : Nat) (e : Tx.Err)     -- an index that can't be created aborts the upgrade
  deriving Repr, Inhabited

structure Opts where
  tx : Tx.Opts := Tx.amended
  serial : Bool := true
  dropNew : Bool := true
  committedOnly : Bool := true
  abortFails : Bool := true
  /-- Not a reading of the text but a schedule: perform requests as early as possible, instead of one per event. -/
  eager : Bool := false
  deriving Repr

def literal : Opts := { tx := Tx.literal, serial := false, dropNew := false, committedOnly := false, abortFails := false }

structure State where
  w : Tx.World := { stores := [], main := [] }
  dbs : List Database := []
  conns : List Connection := []
  txs : List TxInfo := []
  queue : List OpenReq := []             -- every connection queue; those of one name are in order
  tasks : List Task := []
  fresh : Nat := 1
  deriving Inhabited

namespace State

def db? (s : State) (i : Nat) : Option Database := s.dbs.find? (·.id = i)
def conn? (s : State) (i : Nat) : Option Connection := s.conns.find? (·.id = i)
def info? (s : State) (t : Nat) : Option TxInfo := s.txs.find? (·.id = t)
def setDb (s : State) (i : Nat) (f : Database → Database) : State :=
  { s with dbs := s.dbs.map fun d => if d.id = i then f d else d }
def setConn (s : State) (i : Nat) (f : Connection → Connection) : State :=
  { s with conns := s.conns.map fun c => if c.id = i then f c else c }
def setInfo (s : State) (t : Nat) (f : TxInfo → TxInfo) : State :=
  { s with txs := s.txs.map fun x => if x.id = t then f x else x }
def setReq (s : State) (i : Nat) (f : OpenReq → OpenReq) : State :=
  { s with queue := s.queue.map fun r => if r.id = i then f r else r }
def push (s : State) (t : Task) : State := { s with tasks := s.tasks ++ [t] }
def new (s : State) : State × Nat := ({ s with fresh := s.fresh + 1 }, s.fresh)

/-- Finished transactions are dropped from `w`, so a transaction that isn't there has finished. -/
def stateOf (s : State) (t : Nat) : Tx.St := match s.w.tx t with | some x => x.st | none => .finished

/-- "Once all transactions created using connection are complete, connection is closed". Closed ones are forgotten. -/
def closed (s : State) (c : Nat) : Bool :=
  match s.conn? c with
  | none => true
  | some x => x.closePending && s.txs.all fun i => i.conn ≠ c || s.stateOf i.id = .finished

def forgetClosed (s : State) : State :=
  { s with conns := s.conns.filter fun c => !s.closed c.id || s.txs.any fun i => i.conn = c.id }
/-- A transaction's last event has been dispatched. -/
def forget (s : State) (t : Nat) : State := { s with txs := s.txs.filter (·.id ≠ t) }.forgetClosed

/-! ## Aborting -/

/-- "Abort an upgrade transaction", steps 5 and 6: the handles afterwards. A handle of a store or index that existed
before gets its old name back; those created during the transaction keep theirs, and count as deleted. -/
def revertHandles (before now : List StoreMeta) : List StoreMeta :=
  now.map fun h =>
    match before.find? (·.id = h.id) with
    | none => { h with deleted := true, indexes := h.indexes.map ({ · with deleted := true }) }
    | some old => { old with indexes := old.indexes ++
        (h.indexes.filter fun i => old.indexes.all (·.id ≠ i.id)).map ({ · with deleted := true }) }

/-- Undoes everything a transaction did to the database, as part of "abort a transaction". -/
def rollback (s : State) (t : Nat) : State :=
  match s.info? t with
  | none => s
  | some i =>
    match i.before with
    | none => s
    | some old =>
      if i.mode = .versionchange then
        let s := s.setInfo t fun i => { i with handles := revertHandles old.stores i.handles }
        let s := s.setConn i.conn fun c => { c with version := old.version, stores := old.stores }
        let s := { s with queue := s.queue.map fun (r : OpenReq) => match r.stage with
          | .upgrading t' _ => if t' = t then { r with stage := Stage.upgrading t true } else r
          | _ => r }
        s.setDb i.db fun d => { old with upgradeTx := d.upgradeTx }
      else s.setDb i.db fun d => { d with tables := d.tables.map fun x =>
        if x.id ∈ i.scope then (old.tables.find? (·.id = x.id)).getD x else x }

/-- `old` as changed by a function that drops some transaction tasks and adds others at the end. -/
def mergeTasks : List Task → List Tx.Task → List Task
  | [], new => new.map .tx
  | .tx a :: old, b :: new => if a = b then .tx a :: mergeTasks old new else mergeTasks old (b :: new)
  | .tx _ :: old, [] => mergeTasks old []
  | c :: old, new => c :: mergeTasks old new

/-- Runs a function of `Idb.Tx`, and rolls back the transactions that it aborted. -/
def lift (s : State) (f : Tx.World → Tx.World) : State :=
  let w := f { s.w with tasks := s.tasks.filterMap fun | .tx t => some t | _ => none }
  let aborted := w.txs.filterMap fun x =>
    if x.st = .finished && w.tasks.any (fun | .abortEvent t _ => t = x.id | _ => false) then some x.id else none
  let s := { s with
    w := { w with tasks := [], log := [], txs := w.txs.filter (·.st ≠ .finished) }
    tasks := mergeTasks s.tasks w.tasks }
  aborted.foldl rollback s

/-! ## Opening, closing, deleting -/

/-- "Close a database connection". Its waiting is `closed`. -/
def close (s : State) (c : Nat) : State := (s.setConn c ({ · with closePending := true })).forgetClosed

/-- The request has been processed, and a task tells script about it. -/
def finish (s : State) (r : OpenReq) (t : Task) : State :=
  { s with queue := s.queue.filter (·.id ≠ r.id) }.push t

/-- Queues a `versionchange` event at each of the `others`, if they aren't about to close. -/
def announce (s : State) (r : OpenReq) (old : Nat) (new : Option Nat) (others : List Nat) : State :=
  let targets := others.filter fun c => (s.conn? c).any (!·.closePending)
  let s := s.setReq r.id ({ · with stage := .firing targets.length, others := others })
  targets.foldl (fun s c => s.push (.versionchange r.id c old new)) s

/-- "Upgrade a database", up to its last "wait". -/
def upgrade (o : Opts) (s : State) (r : OpenReq) (d : Database) (version : Nat) : State :=
  let (s, t) := s.new
  let s := s.lift fun w => (Tx.runInstr ⟨[], [], []⟩ o.tx w (.openTx t)).setTx t fun x =>
    { x with st := .inactive, cleanup := false, started := true, startQueued := true }
  let info : TxInfo := {
    id := t, conn := r.conn, db := d.id, mode := .versionchange
    scope := d.stores.map (·.id), before := some d, fired := false, handles := d.stores }
  let s := { s with txs := s.txs ++ [info] }
  let s := s.setDb d.id fun d => { d with version := version, upgradeTx := some t }
  (s.setReq r.id ({ · with stage := .upgrading t false })).push (.upgradeneeded r.id r.conn t d.version version)

/-- "Wait until all previous requests in queue have been processed". -/
def ready (o : Opts) (s : State) (r : OpenReq) : Bool :=
  (s.queue.takeWhile (·.id ≠ r.id)).all fun q =>
    q.name ≠ r.name || (match q.stage with | .upgrading _ _ => !o.serial | _ => false)

/-- The next step of an open or delete request, if it isn't waiting for something. -/
def advance (o : Opts) (s : State) (r : OpenReq) : Option State :=
  let db := s.dbs.find? (·.name = r.name)
  match r.stage with
  | .queued =>
    if !s.ready o r then none else
    if r.delete then
      match db with
      | none => some (s.finish r (.deleted r.id 0))
      | some d => some (s.announce r d.version none ((s.conns.filter (·.db = d.id)).map (·.id)))
    else
      let version := r.version.getD ((db.map (·.version)).getD 1)
      let (s, d) := match db with
        | some d => (s, d)
        | none =>
          let d : Database := { id := s.fresh, name := r.name }
          ({ s with fresh := s.fresh + 1, dbs := s.dbs ++ [d] }, d)
      if d.version > version then some (s.finish r (.openFailed r.id "VersionError")) else
      let others := (s.conns.filter (·.db = d.id)).map (·.id)
      let (s, c) := s.new
      let conn : Connection := { id := c, db := d.id, version, stores := d.stores }
      let s := { s with conns := s.conns ++ [conn] }
      if d.version < version then
        let r := { r with conn := c, version := some version }
        some ((s.setReq r.id fun _ => r).announce r d.version (some version) others)
      else some (s.finish r (.opened r.id c))
  | .firing 0 =>
    let s' := s.setReq r.id ({ · with stage := .closing })
    if r.others.all s.closed then some s'
    else some (s'.push (.blocked r.id ((db.map (·.version)).getD 0) (if r.delete then none else r.version)))
  | .firing _ => none
  | .closing =>
    if !r.others.all s.closed then none else
    match db with
    | none => some (s.finish r (.openFailed r.id "UnknownError"))   -- can't happen: the queue is serial
    | some d =>
      if r.delete then some ({ s with dbs := s.dbs.filter (·.id ≠ d.id) }.finish r (.deleted r.id d.version))
      else some (s.upgrade o r d (r.version.getD 1))
  | .upgrading t aborted =>
    if s.stateOf t ≠ .finished then none else
    let s := if aborted && o.dropNew then { s with dbs := s.dbs.filter fun d => d.name ≠ r.name || d.version ≠ 0 } else s
    if s.closed r.conn then some (s.finish r (.openFailed r.id "AbortError"))
    else if aborted && o.abortFails then some ((s.close r.conn).finish r (.openFailed r.id "AbortError"))
    else some (s.finish r (.opened r.id r.conn))

/-- The end of the task that fires `upgradeneeded`. The automatic commit is left to the lifetime section's rule. -/
def afterUpgradeNeeded (o : Opts) (s : State) (t : Nat) (threw : Bool) : State :=
  let s := s.setInfo t ({ · with fired := true })
  if s.stateOf t ≠ .active then s else
  let s := s.lift (·.setTx t ({ · with st := .inactive }))
  if threw then s.lift (Tx.abortTx o.tx · t (some .abort)) else s

/-- `databases()`: those with version 0 are left out. -/
def list (o : Opts) (s : State) : List (Name × Nat) :=
  let version (d : Database) := match (d.upgradeTx.bind s.info?).bind (·.before) with
    | some old => if o.committedOnly then old.version else d.version
    | none => d.version
  (s.dbs.map fun d => (d.name, version d)).filter (·.2 ≠ 0)

end State
end Idb.Conn
