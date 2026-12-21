import Idb.Connections
import Std.Data.HashMap
import Std.Data.HashSet
/-! # The engine that Node loads

`idb_call` takes one command and gives one answer, both as bytes; `node/lib/engine.mjs` is the other end. All database
behaviour is in `Idb.Tx`, `Idb.Data` and `Idb.Connections`. This file joins them: it keeps the operation and the
result of each request, runs the checks at the start of the API's methods, and drives the "in parallel" steps.

JS calls `step` once per task. It runs every parallel step that can run, then takes one task from the queue and gives
back the event to dispatch. After the dispatch JS calls `after`, and lets the parallel steps run again. JS calls `cleanup` at the end of every microtask checkpoint.

Choices where the text allows several:
* A transaction performs its next request only when the event of the one before has been dispatched (unless `eager`).
* A request on a transaction that stopped being active while its arguments were converted (a getter can call
  `abort()`) gives a TransactionInactiveError. The text would break an assertion.
* "Clone" ends by making the transaction active, even if the value's getter aborted it. Here only if it is still inactive.
* `createIndex` and the two deletions change the script-visible names at once, and the records in request order, as
  the prose after their algorithms says. They have no request object, so no event.
* `createObjectStore`/`deleteObjectStore` need the upgrade transaction to be this connection's own. By the letter, an old
  closed connection could change the schema during another connection's upgrade. -/
open Idb Idb.Data Idb.Conn
namespace Engine

/-! ## Requests -/

inductive Work
  | op (store : Nat) (index : Option Nat) (op : Data.Op)      -- `op`'s own store and index are filled in later
  | put (store : Nat) (key : Option Key) (value : Nat) (add inject : Bool)
  | open (cursor : Nat)
  | move (cursor : Nat) (op : Data.Op)
  | createIndex (store : Nat) (index : IndexMeta)
  | deleteIndex (store index : Nat)
  | deleteStore (store : Nat)
  deriving Inhabited

def Work.schema : Work → Bool | .createIndex .. | .deleteIndex .. | .deleteStore .. => true | _ => false

structure Cur where
  tx : Nat
  store : Nat
  index : Option Nat
  c : Data.Cursor
  deriving Inhabited

/-- Which event is being dispatched. -/
inductive Now | nothing | request | upgradeneeded (t : Nat) | ended (t : Nat)
  deriving Inhabited

structure Eng where
  s : Conn.State := {}
  o : Conn.Opts := {}
  work : Std.HashMap Nat Work := {}
  outs : Std.HashMap Nat Out := {}
  cursors : Std.HashMap Nat Cur := {}
  upgrades : Std.HashSet Nat := {}          -- every upgrade transaction ever; a finished one is only known by this
  now : Now := .nothing
  need : Option (Nat × Nat) := none         -- transaction and request waiting for JS to evaluate key paths
  deriving Inhabited

def noProg : Tx.Prog := ⟨[], [], []⟩

def Eng.lift (e : Eng) (f : Tx.World → Tx.World) : Eng := { e with s := e.s.lift f }
def Eng.new (e : Eng) : Eng × Nat := let (s, i) := e.s.new; ({ e with s }, i)

/-- The table with a request's data, and its database. -/
def Eng.table (e : Eng) (t store : Nat) : Option Table := do
  (← e.s.db? (← e.s.info? t).db).tables.find? (·.id = store)

def Eng.setTable (e : Eng) (t : Nat) (x : Table) : Eng :=
  match e.s.info? t with
  | none => e
  | some i => { e with s := e.s.setDb i.db fun d => { d with tables := d.tables.map fun y => if y.id = x.id then x else y } }

/-! ## Performing requests -/

def fill (index : Option Nat) : Data.Op → Data.Op
  | .get _ _ r => .get 0 index r
  | .getKey _ _ r => .getKey 0 index r
  | .count _ _ r => .count 0 index r
  | .getAll _ _ r c d => .getAll 0 index r c d
  | .openCursor _ _ r d k => .openCursor 0 index r d k
  | op => op

def _root_.Idb.Conn.Table.position (x : Table) (index : Option Nat) : Option Nat := index.map fun i => x.indexes.findIdx (·.1 = i)

/-- What "asynchronously execute a request" does after performing the operation. This is `Tx.execute` with the operation
taken out, because that one can only perform the operations of its own small stores. -/
def Eng.processed (e : Eng) (t r : Nat) (out : Out) : Eng :=
  let res : Tx.Res := match out with | .error _ => .err .constraint | _ => .ok
  let schema := ((e.work[r]?).map Work.schema).getD false
  let committing := e.s.stateOf t = .committing
  let failed := match res with | .err _ => true | _ => false
  if !e.o.tx.failureDooms && committing && failed then e.lift (Tx.abortTx e.o.tx · t (some .constraint)) else
  let e := e.lift fun w =>
    let w := w.setTx t fun x => { x with
      doomed := x.doomed <|> (if x.st = .committing then res.error else none)
      -- A failed `createIndex` stays in the list, so that the transaction can't commit before the task that aborts it.
      reqs := if schema && (committing || !failed) then x.reqs.filter (·.id ≠ r)
        else x.reqs.map fun q => if q.id = r then { q with result := some res } else q }
    if schema then w else w.queue [.deliver t r res]
  if schema then
    if failed && !committing then { e with s := e.s.push (.abortWith t .constraint) } else { e with work := e.work.erase r }
  else { e with outs := e.outs.insert r out }

def dedupe (ks : List Key) : List Key :=
  (ks.foldl (fun (acc : List Key) k => if acc.any (eq k) then acc else k :: acc) []).reverse

/-- Performs request `r`. `value` and `iks` are what JS found: for `put`, the value with a generated key put into it and
one `IndexKey` for each index; for `createIndex`, one for each record. -/
def Eng.perform (e : Eng) (t r : Nat) (value : Nat) (iks : List IndexKey) : Eng :=
  let e := { e with need := none }
  let work := (e.work[r]?).getD default
  let cursor (id : Nat) (op : Cur → Data.Op) : Eng := Id.run do
    let some cur := e.cursors[id]? | return e.processed t r .none
    let some x := e.table t cur.store | return e.processed t r .none
    let position := x.position cur.index
    let (st, out) := Data.run
      { stores := [x.data], cursor := some { cur.c with store := 0, index := position, gotValue := true } } (fill position (op cur))
    let c := match st.cursor with | some c => c | none => { cur.c with gotValue := false }
    ({ e with cursors := e.cursors.insert id { cur with c } }).processed t r out
  let store := match work with
    | .op s _ _ | .put s .. | .createIndex s _ | .deleteIndex s _ | .deleteStore s => s | _ => 0
  match work, e.table t store with
  | .open id, _ => cursor id fun c => .openCursor 0 none c.c.range c.c.direction c.c.keyOnly
  | .move id op, _ => cursor id fun _ => op
  | _, none => e.processed t r .none                 -- can't happen: using a deleted store throws
  | .op _ index op, some x =>
    let (st, out) := Data.run { stores := [x.data] } (match fill (x.position index) op with
      | .delete _ r => .delete 0 r | .clear _ => .clear 0 | op => op)
    (e.setTable t { x with data := st.store 0 }).processed t r out
  | .put _ key _ add _, some x =>
    let (st, out) := Data.run { stores := [x.data] } (.put 0 key value iks add)
    (e.setTable t { x with data := st.store 0 }).processed t r out
  | .createIndex _ i, some x =>
    -- Existing records go into a new index one by one, like `storeInIndexes` does it for one record.
    let start : Data.Index := { spec := ⟨i.unique, i.multi⟩ }
    match (x.data.records.zip iks).foldlM (fun ix ((k, _), ik) => storeInIndex ix ik k) start with
    | none => e.processed t r (.error "ConstraintError")
    | some ix =>
      (e.setTable t { x with
        indexes := x.indexes ++ [(i.id, i.keyPath)]
        data := { x.data with indexes := x.data.indexes ++ [ix] } }).processed t r .done
  | .deleteIndex _ i, some x =>
    let keep := (x.indexes.zip x.data.indexes).filter (·.1.1 ≠ i)
    (e.setTable t { x with indexes := keep.map (·.1), data := { x.data with indexes := keep.map (·.2) } }).processed t r .done
  | .deleteStore s, some _ =>
    let db := ((e.s.info? t).map (·.db)).getD 0
    ({ e with s := e.s.setDb db fun d => { d with tables := d.tables.filter (·.id ≠ s) } }).processed t r .done

/-- What JS has to evaluate before a request can be performed. -/
structure Question where
  values : List Nat                 -- `createIndex`: every record's value. `put`: the new value
  key : Option Key := none          -- a generated key to put into the value first
  paths : List (Nat × Bool)         -- key paths, with the multiEntry flags
  deriving Inhabited

def Eng.question (e : Eng) (t r : Nat) : Option Question := do
  match ← e.work[r]? with
  | .put store key v _ inject =>
    let x ← e.table t store
    let key := match key, x.data.generator with
      | none, some n => if inject && n ≤ maxGenerated then some (natToKey n) else none
      | _, _ => none
    let paths := (x.indexes.zip x.data.indexes).map fun ((_, p), i) => (p, i.spec.multi)
    if key.isNone && paths.isEmpty then none else some { values := [v], key, paths }
  | .createIndex store i =>
    let x ← e.table t store
    if x.data.records.isEmpty then none else some { values := x.data.records.map (·.2), paths := [(i.keyPath, i.multi)] }
  | _ => none

/-! ## The "in parallel" steps -/

/-- `Tx.canStart` finds a transaction's scope by its position in a program, so give it one of the live transactions. -/
def canStart (e : Eng) (x : Tx.Tx) : Bool :=
  let live := e.s.w.txs
  let define (y : Tx.Tx) : Tx.TxDef :=
    match e.s.info? y.id with
    | some i => { scope := i.scope, rw := i.mode ≠ .readonly }
    | none => { scope := [], rw := false }
  let prog : Tx.Prog := { noProg with txs := live.map define }
  let number (y : Tx.Tx) : Tx.Tx := { y with id := live.findIdx (·.id = y.id), reqs := [] }
  Tx.canStart prog { e.s.w with txs := live.map number } (number x)

/-- One step of one transaction. The parts are those of `Tx.next`. -/
def txStep (e : Eng) (x : Tx.Tx) : Option (Eng × Option Question) := do
  if !x.startQueued then
    if canStart e x then
      return ((e.lift (·.setTx x.id ({ · with startQueued := true }))).lift (·.queue [.start x.id]), none)
  if e.o.tx.prose && x.started && x.st = .inactive && x.reqs.isEmpty && ((e.s.info? x.id).map (·.fired)).getD true then
    return (e.lift (Tx.commitTx e.o.tx · x.id), none)
  if (Tx.land e.o.tx e.s.w x).isSome then
    return (e.lift fun w => (Tx.land e.o.tx w x).getD w, none)
  guard x.started
  let r ← if e.o.eager then x.reqs.find? (·.result.isNone) else x.reqs.head?
  guard r.result.isNone
  match e.question x.id r.id with
  | some q => return ({ e with need := some (x.id, r.id) }, some q)
  | none =>
    let v := match e.work[r.id]? with | some (.put _ _ v _ _) => v | _ => 0
    return (e.perform x.id r.id v [], none)

def parallelStep (e : Eng) : Option (Eng × Option Question) :=
  match e.s.queue.findSome? (e.s.advance e.o) with
  | some s => some ({ e with s }, none)
  | none => e.s.w.txs.findSome? (txStep e)

/-! ## Tasks -/

inductive Msg
  | idle
  | question (q : Question)
  | success (r : Nat) (out : Out)
  | error (r : Nat) (name : String)
  | complete (t : Nat)
  | abort (t : Nat) (e : Option Tx.Err)
  | task (t : Conn.Task)
  deriving Inhabited

def errName : Tx.Err → String
  | .constraint => "ConstraintError" | .abort => "AbortError" | .inactive => "TransactionInactiveError"
  | .invalidState => "InvalidStateError" | .readOnly => "ReadOnlyError"

def Eng.endUpgrade (e : Eng) (t : Nat) : Eng :=
  match e.s.info? t with
  | some i => if i.mode = .versionchange then { e with s := e.s.setDb i.db ({ · with upgradeTx := none }) } else e
  | none => e

/-- Starts a task; `none` if there is nothing for script to see. -/
def runTask (e : Eng) (task : Conn.Task) : Eng × Option Msg :=
  let run (t : Tx.Task) := e.lift (Tx.runTask noProg · t)
  match task with
  | .tx (.start t) =>
    let e := run (.start t)
    ({ e with s := e.s.setInfo t fun i => { i with before := if i.mode = .readwrite then e.s.db? i.db else none } }, none)
  | .tx (.deliver t r res) =>
    let e := run (.deliver t r res)
    let out := (e.outs[r]?).getD .none
    let e := { e with now := .request, outs := e.outs.erase r, work := e.work.erase r }
    (e, some (match res with | .err x => .error r (errName x) | _ => .success r out))
  | .tx (.aborted r) =>
    let schema := ((e.work[r]?).map Work.schema).getD false
    let e := { e with outs := e.outs.erase r, work := e.work.erase r }
    if schema then (e, none) else
    ({ e with now := .request, s := { e.s with w := Tx.runTask noProg e.s.w (.aborted r) } }, some (.error r "AbortError"))
  | .tx (.complete t) => ({ (run (.complete t)).endUpgrade t with now := .ended t }, some (.complete t))
  | .tx (.abortEvent t x) => ({ (run (.abortEvent t x)).endUpgrade t with now := .ended t }, some (.abort t x))
  | .upgradeneeded _ _ t _ _ =>
    ({ e.lift (·.setTx t ({ · with st := .active })) with now := .upgradeneeded t, upgrades := e.upgrades.insert t }, some (.task task))
  | .versionchange r c _ _ =>
    -- The event isn't fired at a connection that has been closed since.
    let fired := (e.s.conn? c).any (!·.closePending)
    let e := { e with s := e.s.setReq r fun q => { q with stage := match q.stage with | .firing (n + 1) => .firing n | x => x } }
    if fired then (e, some (.task task)) else (e, none)
  | .abortWith t x => (e.lift (Tx.abortTx e.o.tx · t (some x)), none)
  | t => (e, some (.task t))

/-- All parallel steps, then if `tasks` one task that script can see. -/
partial def step (tasks : Bool) (e : Eng) : Eng × Msg :=
  match parallelStep e with
  | some (e, some q) => (e, .question q)
  | some (e, none) => step tasks e
  | none =>
    if !tasks then (e, .idle) else
    match e.s.tasks with
    | [] => (e, .idle)
    | t :: rest =>
      match runTask { e with now := .nothing, s := { e.s with tasks := rest } } t with
      | (e, some m) => (e, m)
      | (e, none) => step tasks e

/-- The rest of the task, after the event has been dispatched. -/
def Eng.after (e : Eng) (threw canceled : Bool) : Eng × Option (Nat × Option Tx.Err) :=
  let before := e.s.w.txs.map (·.id)
  let steps := e.s.w.main
  let e := { e with s := { e.s with w := { e.s.w with threw, canceled, main := [] } } }
  let e := steps.foldl (fun e s => e.lift (Tx.runStep noProg e.o.tx · s)) e
  let e := match e.now with
    | .upgradeneeded t => { e with s := e.s.afterUpgradeNeeded e.o t threw }
    | .ended t => { e with
        s := e.s.forget t
        cursors := if e.cursors.isEmpty then e.cursors else e.cursors.filter fun _ c => c.tx ≠ t }
    | _ => e
  ({ e with now := .nothing }, e.s.tasks.findSome? fun
    | .tx (.abortEvent t x) => if before.contains t then some (t, x) else none
    | _ => none)

/-! ## The methods -/

abbrev M := StateT Eng (Except String)

def fail (name : String) : M α := throw name
def state (t : Nat) : M Tx.St := return (← get).s.stateOf t
def needActive (t : Nat) : M Unit := do if (← state t) ≠ .active then fail "TransactionInactiveError"

/-- "store has been deleted" / "index or its store has been deleted". -/
def Eng.gone (e : Eng) (store : Nat) (index : Option Nat) : Bool :=
  !e.s.dbs.any fun d => d.stores.any fun s => s.id = store && index.all fun i => s.indexes.any (·.id = i)

def needSource (store : Nat) (index : Option Nat) : M Unit := do
  if (← get).gone store index then fail "InvalidStateError"
def needWritable (t : Nat) : M Unit := do
  if ((← get).s.info? t).any (·.mode = .readonly) then fail "ReadOnlyError"
def needUpgrade (t : Nat) : M Unit := do if !(← get).upgrades.contains t then fail "InvalidStateError"

/-- How every method that makes a request on a store or index starts. -/
def check (t store : Nat) (index : Option Nat) (write : Bool) : M Unit := do
  needSource store index; needActive t; if write then needWritable t

def storeMeta (t store : Nat) : M StoreMeta := do
  let e ← get
  match (e.s.info? t).bind fun i => (e.s.conn? i.conn).bind (·.stores.find? (·.id = store)) with
  | some m => return m
  | none => fail "InvalidStateError"

/-- "Asynchronously execute a request", up to its parallel part. -/
def place (t : Nat) (w : Work) : M Nat := do
  needActive t
  let (e, r) := (← get).new
  set { e.lift (·.setTx t fun x => { x with reqs := x.reqs ++ [{ id := r }] }) with work := e.work.insert r w }
  return r

/-- The checks of `add`/`put` that come before the key is converted. -/
def checkPut (t store : Nat) (keyGiven : Bool) : M Unit := do
  check t store none true
  let m ← storeMeta t store
  if m.keyPath ≠ 0 && keyGiven then fail "DataError"
  if m.keyPath = 0 && !m.auto && !keyGiven then fail "DataError"

/-- What JS found at the store's key path, or was given as a key. -/
inductive KeyArg | none | key (k : Key) | invalid | failure (injectable : Bool)

def put (t store : Nat) (add : Bool) (value : Nat) (arg : KeyArg) : M Nat := do
  needActive t
  let m ← storeMeta t store
  match arg with
  | .none => place t (.put store .none value add false)
  | .key k => place t (.put store (some k) value add false)
  | .invalid => fail "DataError"
  | .failure injectable =>
    if !m.auto || !injectable then fail "DataError"
    place t (.put store .none value add true)

def openCursor (t store : Nat) (index : Option Nat) (r : Range) (d : Direction) (keyOnly : Bool) : M (Nat × Nat) := do
  check t store index false
  let (e, c) := (← get).new
  let cursor : Data.Cursor := { store := 0, index := index.map fun _ => 0, range := r, direction := d, keyOnly }
  set { e with cursors := e.cursors.insert c { tx := t, store, index, c := cursor } }
  return (← place t (.open c), c)

/-- What `Data.run` would throw. An empty store is enough, because that only depends on the cursor. -/
def cursorError (c : Data.Cursor) (op : Data.Op) : Option String :=
  match Data.run { stores := [{}], cursor := some c } op with
  | (_, .throws n) => some n
  | _ => none

/-- The checks of the cursor's methods before their arguments are converted. -/
def checkCursor (id : Nat) (write : Bool) (op : Data.Op) : M Cur := do
  let some cur := (← get).cursors[id]? | fail "TransactionInactiveError"   -- cursors are forgotten when they finish
  needActive cur.tx
  if write then needWritable cur.tx
  needSource cur.store cur.index
  match cursorError cur.c op with
  | some "DataError" => pure ()                                            -- about the key, which isn't known yet
  | some n => fail n
  | none => pure ()
  return cur

def moveCursor (id : Nat) (op : Data.Op) : M Nat := do
  let cur ← checkCursor id false op
  if let some n := cursorError cur.c op then fail n
  modify fun e => { e with cursors := e.cursors.insert id { cur with c := { cur.c with gotValue := false } } }
  place cur.tx (.move id op)

def cursorPut (id value : Nat) (arg : KeyArg) : M Nat := do
  let cur ← checkCursor id true (.update 0 [])
  let some k := cur.c.objectStorePosition | fail "InvalidStateError"
  match arg with
  | .none => pure ()
  | .key k' => if !eq k k' then fail "DataError"
  | _ => fail "DataError"
  place cur.tx (.put cur.store (some k) value false false)

def cursorDelete (id : Nat) : M Nat := do
  let cur ← checkCursor id true .deleteAtCursor
  let some k := cur.c.objectStorePosition | fail "InvalidStateError"
  place cur.tx (.op cur.store none (.delete 0 (only k)))

/-! ### Transactions and connections -/

def openDb (name : Name) (version : Option Nat) (delete : Bool) : M Nat := do
  let (e, r) := (← get).new
  let request : OpenReq := { id := r, name, delete, version }
  set { e with s := { e.s with queue := e.s.queue ++ [request] } }
  return r

def transaction (c : Nat) (mode : Option Mode) (names : List Name) : M (Nat × List StoreMeta) := do
  let e ← get
  if e.s.txs.any fun i => i.conn = c && i.mode = .versionchange && e.s.stateOf i.id ≠ .finished then fail "InvalidStateError"
  let some conn := e.s.conn? c | fail "InvalidStateError"
  if conn.closePending then fail "InvalidStateError"
  let scope := names.eraseDups
  let some stores := scope.mapM fun n => conn.stores.find? (·.name = n) | fail "NotFoundError"
  if stores.isEmpty then fail "InvalidAccessError"
  let some mode := mode | fail "TypeError"
  let (e, t) := e.new
  let info : TxInfo := { id := t, conn := c, db := conn.db, mode, scope := stores.map (·.id) }
  set { e.lift (Tx.runInstr noProg e.o.tx · (.openTx t)) with s.txs := e.s.txs ++ [info] }
  return (t, stores)

/-- `commit()` and `abort()`: `Tx.runInstr` does the checks, and logs an exception instead of throwing it. -/
def instr (i : Tx.Instr) : M Unit := do
  let e ← get
  if (Tx.runInstr noProg e.o.tx { e.s.w with log := [] } i).log.isEmpty then
    match i with
    | .commit t | .abort t => if (← state t) = .finished then fail "InvalidStateError"
    | _ => pure ()
    set (e.lift (Tx.runInstr noProg e.o.tx · i))
  else fail "InvalidStateError"

/-- Changes what script sees of the stores, in the database, the connection and the transaction's handles. -/
def changeStores (t : Nat) (f : List StoreMeta → List StoreMeta) : M Unit := modify fun e =>
  match e.s.info? t with
  | none => e
  | some i =>
    let live ms := ((f ms).filter (!·.deleted)).map fun m => { m with indexes := m.indexes.filter (!·.deleted) }
    let s := e.s.setDb i.db fun d => { d with stores := live d.stores }
    let s := s.setConn i.conn fun c => { c with stores := live c.stores }
    { e with s := s.setInfo t fun i => { i with handles := f i.handles } }

def changeStore (t store : Nat) (f : StoreMeta → StoreMeta) : M Unit :=
  changeStores t (·.map fun m => if m.id = store then f m else m)

/-- "database's upgrade transaction if it is not null", and the checks after that. -/
def upgradeOf (c : Nat) : M (Nat × Database) := do
  let e ← get
  let some d := (e.s.conn? c).bind fun c => e.s.db? c.db | fail "InvalidStateError"
  let some t := d.upgradeTx | fail "InvalidStateError"
  if ((e.s.info? t).map (·.conn)) ≠ some c then fail "InvalidStateError"
  needActive t
  return (t, d)

inductive PathKind | null | empty | string | sequence | invalid
  deriving DecidableEq

def createStore (c : Nat) (name : Name) (keyPath : Nat) (kind : PathKind) (auto : Bool) : M Nat := do
  let (t, d) ← upgradeOf c
  if kind = .invalid then fail "SyntaxError"
  if d.stores.any (·.name = name) then fail "ConstraintError"
  if auto && (kind = .empty || kind = .sequence) then fail "InvalidAccessError"
  let (e, i) := (← get).new
  let table : Table := { id := i, data := { generator := if auto then some 1 else none } }
  let store : StoreMeta := { id := i, name, keyPath, auto }
  set { e with s := e.s.setDb d.id fun d => { d with tables := d.tables ++ [table] } }
  changeStores t (· ++ [store])
  return i

def deleteStore (c : Nat) (name : Name) : M Unit := do
  let (t, d) ← upgradeOf c
  let some m := d.stores.find? (·.name = name) | fail "NotFoundError"
  let _ ← place t (.deleteStore m.id)
  changeStore t m.id fun m => { m with deleted := true, indexes := m.indexes.map ({ · with deleted := true }) }

def createIndex (t store : Nat) (name : Name) (keyPath : Nat) (kind : PathKind) (unique multi : Bool) : M Nat := do
  needUpgrade t; needSource store none; needActive t
  let m ← storeMeta t store
  if m.indexes.any (·.name = name) then fail "ConstraintError"
  if kind = .invalid then fail "SyntaxError"
  if kind = .sequence && multi then fail "InvalidAccessError"
  let (e, i) := (← get).new
  set e
  let ix : IndexMeta := { id := i, name, keyPath, unique, multi }
  let _ ← place t (.createIndex store ix)
  changeStore t store fun m => { m with indexes := m.indexes ++ [ix] }
  return i

def deleteIndex (t store : Nat) (name : Name) : M Unit := do
  needUpgrade t; needSource store none; needActive t
  let some i := (← storeMeta t store).indexes.find? (·.name = name) | fail "NotFoundError"
  let _ ← place t (.deleteIndex store i.id)
  changeStore t store fun m => { m with indexes := m.indexes.map fun j => if j.id = i.id then { j with deleted := true } else j }

def renameStore (t store : Nat) (name : Name) : M Unit := do
  needSource store none; needUpgrade t; needActive t
  let m ← storeMeta t store
  if m.name = name then return
  let e ← get
  if (((e.s.info? t).bind (e.s.db? ·.db)).map (·.stores)).getD [] |>.any (·.name = name) then fail "ConstraintError"
  changeStore t store ({ · with name })

def renameIndex (t store index : Nat) (name : Name) : M Unit := do
  needUpgrade t; needActive t; needSource store (some index)
  let m ← storeMeta t store
  if m.indexes.any fun i => i.id = index && i.name = name then return
  if m.indexes.any (·.name = name) then fail "ConstraintError"
  changeStore t store fun m => { m with indexes := m.indexes.map fun j => if j.id = index then { j with name } else j }

/-- The stores in a transaction's scope; for an upgrade transaction, all of them. -/
def scopeOf (e : Eng) (t : Nat) : List StoreMeta := Option.getD (dflt := []) do
  let i ← e.s.info? t
  let c ← e.s.conn? i.conn
  return if i.mode = .versionchange then c.stores else c.stores.filter (i.scope.contains ·.id)

def objectStore (t : Nat) (name : Name) : M Nat := do
  if (← state t) = .finished then fail "InvalidStateError"
  match (scopeOf (← get) t).find? (·.name = name) with
  | some m => return m.id
  | none => fail "NotFoundError"

def index (t store : Nat) (name : Name) : M Nat := do
  needSource store none
  if (← state t) = .finished then fail "InvalidStateError"
  match (← storeMeta t store).indexes.find? (·.name = name) with
  | some i => return i.id
  | none => fail "NotFoundError"

/-- Every value that is still in a store, so that JS can forget the others. Only right when nothing is running. -/
def Eng.values (e : Eng) : Option (List Nat) :=
  if !e.s.txs.isEmpty then none else
  some (e.s.dbs.flatMap fun d => d.tables.flatMap fun t => t.data.records.map (·.2))

/-! ## Bytes -/

structure In where
  bytes : ByteArray
  pos : Nat := 0

abbrev R := StateM In
def u8 : R Nat := modifyGet fun i => ((i.bytes.get! i.pos).toNat, { i with pos := i.pos + 1 })
def bool : R Bool := return (← u8) ≠ 0
def u16 : R Nat := return (← u8) * 256 + (← u8)
def u32 : R Nat := return (← u16) * 65536 + (← u16)
def u64 : R Nat := return (← u32) * 4294967296 + (← u32)
def many (n : Nat) (x : R α) : R (List α) := do
  let mut a : Array α := #[]
  for _ in [0:n] do a := a.push (← x)
  return a.toList
def list (x : R α) : R (List α) := do many (← u32) x
def opt (x : R α) : R (Option α) := do if ← bool then some <$> x else return none
def signBit : Nat := 9223372036854775808
/-- A double, as an integer that orders like it; see `Idb.Data`. -/
def double : R Int := return let n := ← u64; if n ≥ signBit then -(Int.ofNat (n - signBit)) else Int.ofNat n
partial def key : R Key := do
  match ← u8 with
  | 0 => return .num (← double) | 1 => return .date (← double)
  | 2 => return .str (← list u16) | 3 => return .bin (← list u8)
  | _ => return .arr (← list key)
def range : R Range := return { lower := ← opt key, upper := ← opt key, lowerOpen := ← bool, upperOpen := ← bool }
def name : R Name := list u16
def direction : R Direction := return match ← u8 with | 0 => .next | 1 => .nextunique | 2 => .prev | _ => .prevunique
def pathKind : R PathKind := return match ← u8 with | 0 => .null | 1 => .empty | 2 => .string | 3 => .sequence | _ => .invalid
def keyArg : R KeyArg := do
  match ← u8 with
  | 0 => return .none | 1 => return .key (← key) | 2 => return .invalid | 3 => return .failure true | _ => return .failure false
def indexKey : R IndexKey := do
  match ← u8 with | 0 => return .invalid | 1 => return .one (← key) | _ => return .many (dedupe (← list key))

abbrev Out8 := ByteArray
def w8 (n : Nat) (b : Out8) : Out8 := b.push n.toUInt8
def w16 (n : Nat) (b : Out8) : Out8 := (b.push (n / 256).toUInt8).push n.toUInt8
def w32 (n : Nat) (b : Out8) : Out8 := w16 (n % 65536) (w16 (n / 65536) b)
def w64 (n : Nat) (b : Out8) : Out8 := w32 (n % 4294967296) (w32 (n / 4294967296) b)
def wbool (x : Bool) : Out8 → Out8 := w8 (if x then 1 else 0)
def wlist (f : α → Out8 → Out8) (xs : List α) (b : Out8) : Out8 := xs.foldl (fun b x => f x b) (w32 xs.length b)
def wopt (f : α → Out8 → Out8) : Option α → Out8 → Out8 | none, b => w8 0 b | some x, b => f x (w8 1 b)
def wdouble (n : Int) : Out8 → Out8 := w64 (if n < 0 then n.natAbs + signBit else n.natAbs)
partial def wkey (k : Key) (b : Out8) : Out8 :=
  match k with
  | .num n => wdouble n (w8 0 b) | .date n => wdouble n (w8 1 b)
  | .str u => wlist w16 u (w8 2 b) | .bin u => wlist w8 u (w8 3 b)
  | .arr ks => wlist wkey ks (w8 4 b)
def wstr (s : String) : Out8 → Out8 := wlist (fun c => w8 c.toNat) s.toList
def wname : Name → Out8 → Out8 := wlist w16
def wrec (r : Rec) (b : Out8) : Out8 := w32 r.value (wkey r.primary (wkey r.key b))

/-- "Create a sorted name list". -/
def sorted (f : α → Name) (xs : List α) : List α := xs.mergeSort fun a b => cmpList (f a) (f b) != .gt

def windex (i : IndexMeta) (b : Out8) : Out8 :=
  wbool i.deleted (wbool i.multi (wbool i.unique (w32 i.keyPath (wname i.name (w32 i.id b)))))
def wstore (m : StoreMeta) (b : Out8) : Out8 :=
  wlist windex (sorted (·.name) m.indexes) (wbool m.deleted (wbool m.auto (w32 m.keyPath (wname m.name (w32 m.id b)))))
def wstores (ms : List StoreMeta) : Out8 → Out8 := wlist wstore (sorted (·.name) ms)

def wout (o : Out) (b : Out8) : Out8 :=
  match o with
  | .value v => w32 v (w8 1 b) | .key k => wkey k (w8 2 b) | .count n => w32 n (w8 3 b)
  | .recs rs => wlist wrec rs (w8 4 b) | .cursor r => wrec r (w8 5 b)
  | _ => w8 0 b

def wmsg (m : Msg) (b : Out8) : Out8 :=
  match m with
  | .idle => w8 0 b
  | .question q =>
    wlist (fun (p, m) b => wbool m (w32 p b)) q.paths (wopt wkey q.key (wlist w32 q.values (w8 1 b)))
  | .success r o => wout o (w32 r (w8 2 b))
  | .error r n => wstr n (w32 r (w8 3 b))
  | .complete t => w32 t (w8 4 b)
  | .abort t x => wopt (fun x => wstr (errName x)) x (w32 t (w8 5 b))
  | .task (.upgradeneeded r c t o n) => w64 n (w64 o (w32 t (w32 c (w32 r (w8 6 b)))))
  | .task (.versionchange _ c o n) => wopt w64 n (w64 o (w32 c (w8 7 b)))
  | .task (.blocked r o n) => wopt w64 n (w64 o (w32 r (w8 8 b)))
  | .task (.opened r c) => w32 c (w32 r (w8 9 b))
  | .task (.openFailed r n) => wstr n (w32 r (w8 10 b))
  | .task (.deleted r o) => w64 o (w32 r (w8 11 b))
  | .task (.databases r ds) => wlist (fun (n, v) b => w64 v (wname n b)) ds (w32 r (w8 12 b))
  | .task _ => w8 0 b

/-! ## Commands -/

def source : R (Nat × Nat × Option Nat) := return (← u32, ← u32, ← opt u32)

/-- Reads the command's arguments and gives what to run. -/
def command : R (M (Out8 → Out8)) := do
  let id (x : M Nat) : M (Out8 → Out8) := w32 <$> x
  let unit (x : M Unit) : M (Out8 → Out8) := (fun _ b => b) <$> x
  match ← u8 with
  | 1 => let n ← name; let v ← opt u64; return id (openDb n v false)
  | 2 => let n ← name; return id (openDb n none true)
  | 3 => return id do
      let (e, r) := (← get).new
      set { e with s := e.s.push (.databases r (e.s.list e.o)) }
      return r
  | 4 => let c ← u32; return unit (modify fun e => { e with s := e.s.close c })
  | 5 =>
    let c ← u32; let m ← u8; let ns ← list name
    let mode := match m with | 0 => some Mode.readonly | 1 => some .readwrite | _ => none
    return do let (t, ms) ← transaction c mode ns; return fun b => wstores ms (w32 t b)
  | 6 => let c ← u32; let n ← name; let p ← u32; let k ← pathKind; let a ← bool; return id (createStore c n p k a)
  | 7 => let c ← u32; let n ← name; return unit (deleteStore c n)
  | 8 =>
    let t ← u32; let s ← u32; let n ← name; let p ← u32; let k ← pathKind; let u ← bool; let m ← bool
    return id (createIndex t s n p k u m)
  | 9 => let t ← u32; let s ← u32; let n ← name; return unit (deleteIndex t s n)
  | 10 => let t ← u32; let s ← u32; let n ← name; return unit (renameStore t s n)
  | 11 => let t ← u32; let s ← u32; let i ← u32; let n ← name; return unit (renameIndex t s i n)
  | 12 => let t ← u32; let n ← name; return id (objectStore t n)
  | 13 => let t ← u32; let s ← u32; let n ← name; return id (index t s n)
  | 14 => let (t, s, i) ← source; let w ← bool; return unit (check t s i w)
  | 15 => let t ← u32; let s ← u32; let k ← bool; return unit (checkPut t s k)
  | 16 =>  -- "clone", before and after
    let t ← u32; let starts ← bool
    let (a, z) := if starts then (Tx.St.active, Tx.St.inactive) else (.inactive, .active)
    return unit (modify fun e => { e with s.w := e.s.w.setTx t fun x => { x with st := if x.st = a then z else x.st } })
  | 17 =>
    let (t, s, i) ← source; let k ← u8; let r ← range
    let op ← match k with
      | 0 => pure (Data.Op.get 0 none r) | 1 => pure (.getKey 0 none r) | 2 => pure (.count 0 none r)
      | 3 => let c ← u32; let d ← direction; pure (.getAll 0 none r c d)
      | 4 => pure (.delete 0 r) | _ => pure (.clear 0)
    return id do check t s i (k ≥ 4); place t (.op s i op)
  | 18 => let t ← u32; let s ← u32; let a ← bool; let v ← u32; let k ← keyArg; return id (put t s a v k)
  | 19 =>
    let (t, s, i) ← source; let r ← range; let d ← direction; let k ← bool
    return do let (r, c) ← openCursor t s i r d k; return fun b => w32 c (w32 r b)
  | 20 =>
    let c ← u32; let k ← u8
    let zero := Key.num 0
    let op := match k with
      | 0 => Data.Op.advance 1 | 1 => .continue none | 2 => .continuePrimaryKey zero zero | 3 => .update 0 [] | _ => .deleteAtCursor
    return unit (discard (checkCursor c (k ≥ 3) op))
  | 21 => let c ← u32; let n ← u32; return id (moveCursor c (.advance n))
  | 22 => let c ← u32; let k ← opt key; return id (moveCursor c (.continue k))
  | 23 => let c ← u32; let k ← key; let p ← key; return id (moveCursor c (.continuePrimaryKey k p))
  | 24 => let c ← u32; let v ← u32; let k ← keyArg; return id (cursorPut c v k)
  | 25 => let c ← u32; return id (cursorDelete c)
  | 26 => let t ← u32; return unit (instr (.commit t))
  | 27 => let t ← u32; return unit (instr (.abort t))
  | 28 => let tasks ← bool; return do let (e, m) := step tasks (← get); set e; return wmsg m
  | 29 =>
    let v ← u32; let iks ← list indexKey
    return unit (modify fun e => match e.need with | some (t, r) => e.perform t r v iks | none => e)
  | 30 =>
    let threw ← bool; let canceled ← bool
    return do
      let (e, a) := (← get).after threw canceled; set e
      return wopt (fun (t, x) b => wopt (fun x => wstr (errName x)) x (w32 t b)) a
  | 31 => return unit (modify fun e => { e with s.w := Tx.runStep noProg e.o.tx e.s.w .cleanup })
  | 32 =>  -- a connection's version and stores
    let c ← u32
    return do
      let some c := (← get).s.conn? c | fail "InvalidStateError"
      return fun b => wstores c.stores (w64 c.version b)
  | 33 =>  -- an upgrade transaction's handles
    let t ← u32
    return do
      let some i := (← get).s.info? t | fail "InvalidStateError"
      return wstores i.handles
  | 34 => let a ← key; let b ← key; return pure (w8 (match cmp a b with | .lt => 0 | .eq => 1 | .gt => 2))
  | 35 =>  -- `IDBKeyRange.bound`
    let a ← key; let b ← key
    return do
      if lt b a then fail "DataError"
      return fun b => b
  | 36 => let r ← range; let k ← key; return pure (wbool (r.has k))
  | 37 => return do return wopt (wlist w32) (← get).values
  | 38 =>  -- which readings of the text to use; for experiments
    let bits ← u8
    let b (i : Nat) := bits.testBit i
    return unit (modify fun e => { e with o := {
      tx := { cleanupOnlyActive := b 0, throwTerminates := b 1, failureDooms := b 2 }, serial := b 3, dropNew := b 4, committedOnly := b 5, abortFails := b 6, eager := b 7 } })
  | _ => return fail "UnknownError"

initialize engine : IO.Ref Eng ← IO.mkRef {}

/-- The answer is 0 and the result, or 1 and the name of the exception to throw. -/
@[export idb_call]
def call (bytes : ByteArray) : BaseIO ByteArray := do
  let (run, _) := command.run { bytes }
  let e ← engine.swap {}
  match run.run e with
  | .ok (f, e) => engine.set e; return f (w8 0 .empty)
  | .error n => engine.set e; return wstr n (w8 1 .empty)

end Engine
