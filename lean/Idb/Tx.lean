/-! # Transactions

An executable transcription of the transaction algorithms of w3c/IndexedDB `index.bs` (30 Oct 2026).
A `Prog` is a tiny script. `next` gives every world that can follow a world: the main thread runs one
instruction at a time, and each "in parallel" step may happen between any two of them.

Where the text is broken there is an `Opts` flag, so the literal version stays available.

Reading choices:
* Aborting a transaction also cancels the already queued success/error tasks of its requests.
* Performing an operation and then checking whether the state is committing is one step. Nothing outside the
  transaction can see its data in between, and an abort in between would undo it.
* The database task source is one FIFO queue. HTML's microtask checkpoint runs the cleanup steps after each callback. -/
namespace Idb.Tx

inductive Instr
  | openTx (t : Nat)       -- db.transaction(...)
  | place (r : Nat)        -- store.put / add / get / delete
  | commit (t : Nat)
  | abort (t : Nat)
  | prevent                -- event.preventDefault()
  | throw
  deriving Repr, DecidableEq, Hashable

inductive Op | put (k v : Nat) | add (k v : Nat) | get (k : Nat) | delete (k : Nat)
  deriving Repr, DecidableEq, Hashable

structure ReqDef where
  tx : Nat
  store : Nat
  op : Op
  onSuccess : List Instr := []
  onError : List Instr := []
  deriving Repr

structure TxDef where
  scope : List Nat
  rw : Bool
  deriving Repr

structure Prog where
  txs : List TxDef
  reqs : List ReqDef
  main : List Instr
  deriving Repr

inductive Err | constraint | abort | inactive | invalidState | readOnly
  deriving Repr, DecidableEq, Hashable

inductive Res | ok | value (v : Option Nat) | err (e : Err)
  deriving Repr, DecidableEq, Hashable

inductive St | active | inactive | committing | finished
  deriving Repr, DecidableEq, Hashable

abbrev Store := List (Nat × Nat)   -- sorted by key

/-- `result = none` means "not processed yet". -/
structure Req where
  id : Nat
  result : Option Res := none
  deriving Repr, DecidableEq, Hashable

structure Tx where
  id : Nat
  st : St := .active
  cleanup : Bool := true            -- "cleanup event loop" is set
  started : Bool := false
  startQueued : Bool := false
  reqs : List Req := []             -- "request list"
  commits : Nat := 0                -- runs of "commit a transaction" still waiting in parallel
  doomed : Option Err := none       -- only used by the amendment `failureDooms`
  before : List (Nat × Store) := [] -- the stores as they were, for undoing
  deriving Repr, DecidableEq, Hashable

inductive Task
  | start (t : Nat)
  | deliver (t r : Nat) (res : Res)
  | aborted (r : Nat)               -- the AbortError event at a request of an aborted transaction
  | complete (t : Nat)
  | abortEvent (t : Nat) (e : Option Err)
  deriving Repr, DecidableEq, Hashable

inductive Step
  | run (i : Instr)
  | cleanup
  | after (t : Nat) (error : Option Err)  -- the end of "fire a success event" / "fire an error event"
  deriving Repr, DecidableEq, Hashable

inductive Ev
  | placeThrew (r : Nat) (e : Err) | commitThrew (t : Nat) | abortThrew (t : Nat)
  | success (r : Nat) (res : Res) | error (r : Nat) (e : Err)
  | complete (t : Nat) | aborted (t : Nat) (e : Option Err)
  deriving Repr, DecidableEq, Hashable

structure World where
  txs : List Tx := []
  stores : List (Nat × Store)
  main : List Step
  placed : List Nat := []     -- request definitions already used; each is used at most once
  threw : Bool := false       -- the current dispatch's legacyOutputDidListenersThrowFlag
  canceled : Bool := false    -- the current event's canceled flag
  tasks : List Task := []
  log : List Ev := []         -- newest first
  deriving Repr, DecidableEq, Hashable

structure Opts where
  /-- Apply the lifetime section's "must attempt to commit an inactive transaction when all requests ... have
  completed", which no numbered step does for a transaction without requests. -/
  prose : Bool := true
  /-- #489: the cleanup steps only deactivate a transaction that is still active. -/
  cleanupOnlyActive : Bool := false
  /-- "Fire a success event" terminates after aborting, as "fire an error event" does. -/
  throwTerminates : Bool := false
  /-- A request that fails without its error event having fired before `commit()` dooms the transaction: it keeps its
  own error, every remaining event still fires, and then the transaction aborts with that error instead of writing.
  This replaces the spec's "if result is an error and the state is committing, abort", which gives the
  request an AbortError, and misses requests that failed just before `commit()`. All three browsers follow
  this rule in outline (see `differential/`). -/
  failureDooms : Bool := false
  deriving Repr

def literal : Opts := {}
def amended : Opts := { cleanupOnlyActive := true, throwTerminates := true, failureDooms := true }

/-! ## Data -/

def Store.lookup (k : Nat) : Store → Option Nat
  | [] => none
  | (k', v) :: s => if k = k' then some v else Store.lookup k s

def Store.insert (k v : Nat) : Store → Store
  | [] => [(k, v)]
  | (k', v') :: s =>
    if k < k' then (k, v) :: (k', v') :: s else if k = k' then (k, v) :: s else (k', v') :: Store.insert k v s

def Store.erase (k : Nat) (s : Store) : Store := s.filter (·.1 ≠ k)

def getStore (stores : List (Nat × Store)) (n : Nat) : Store :=
  match stores.find? (·.1 = n) with | some (_, s) => s | none => []

def setStore (stores : List (Nat × Store)) (n : Nat) (s : Store) : List (Nat × Store) :=
  stores.map fun (m, old) => if m = n then (m, s) else (m, old)

def perform (op : Op) (s : Store) : Store × Res :=
  match op with
  | .put k v => (s.insert k v, .ok)
  | .add k v => if (s.lookup k).isSome then (s, .err .constraint) else (s.insert k v, .ok)
  | .get k => (s, .value (s.lookup k))
  | .delete k => (s.erase k, .ok)

/-! ## The algorithms -/

def World.tx (w : World) (t : Nat) : Option Tx := w.txs.find? (·.id = t)
def World.setTx (w : World) (t : Nat) (f : Tx → Tx) : World :=
  { w with txs := w.txs.map fun x => if x.id = t then f x else x }
def World.say (w : World) (e : Ev) : World := { w with log := e :: w.log }
def World.queue (w : World) (ts : List Task) : World := { w with tasks := w.tasks ++ ts }

/-- "Abort a transaction". -/
def abortTx (w : World) (t : Nat) (e : Option Err) : World :=
  match w.tx t with
  | none => w
  | some x =>
    if x.st = .finished then w else
    let w := { w with
      stores := x.before.foldl (fun s (n, old) => setStore s n old) w.stores
      tasks := w.tasks.filter fun | .deliver t' _ _ => t' ≠ t | _ => true }
    let w := w.setTx t fun x => { x with
      st := .finished, before := [], reqs := x.reqs.map fun r => { r with result := some (r.result.getD (.err .abort)) } }
    w.queue (x.reqs.map (.aborted ·.id) ++ [.abortEvent t e])

def Res.error : Res → Option Err | .err e => some e | _ => none
def firstError (rs : List Req) : Option Err := rs.findSome? (·.result.bind Res.error)

/-- "Commit a transaction": the part that isn't in parallel. -/
def commitTx (o : Opts) (w : World) (t : Nat) : World :=
  match w.tx t with
  | none => w
  | some _ =>
    w.setTx t fun x => { x with
      st := .committing, commits := x.commits + 1, doomed := x.doomed <|> (if o.failureDooms then firstError x.reqs else none) }

/-- The rest of a script that threw is skipped. -/
def skipScript : List Step → List Step
  | .run _ :: s => skipScript s
  | s => s

def runInstr (p : Prog) (o : Opts) (w : World) : Instr → World
  | .openTx t => if (w.tx t).isSome then w else { w with txs := w.txs ++ [{ id := t }] }
  | .place r =>
    if r ∈ w.placed then w else
    match p.reqs[r]? with
    | none => w
    | some d => match w.tx d.tx, p.txs[d.tx]? with
      | some x, some td =>
        if x.st ≠ .active then w.say (.placeThrew r .inactive)
        else if !td.rw && (match d.op with | .get _ => false | _ => true) then w.say (.placeThrew r .readOnly)
        else { w.setTx d.tx fun x => { x with reqs := x.reqs ++ [{ id := r }] } with placed := r :: w.placed }
      | _, _ => w
  | .commit t =>
    match w.tx t with
    | none => w
    | some x => if x.st ≠ .active then w.say (.commitThrew t) else commitTx o w t
  | .abort t =>
    match w.tx t with
    | none => w
    | some x => if x.st = .committing ∨ x.st = .finished then w.say (.abortThrew t) else abortTx w t none
  | .prevent => { w with canceled := true }
  | .throw => { w with threw := true, main := skipScript w.main }

/-- The end of "fire a success event" (`e = none`) and "fire an error event", after the dispatch. -/
def afterEvent (o : Opts) (w : World) (t : Nat) (e : Option Err) : World :=
  match w.tx t with
  | none => w
  | some x =>
    if x.st ≠ .active then w else
    let w := w.setTx t fun x => { x with st := .inactive }
    let commitIfDone (w : World) := if x.reqs.isEmpty then commitTx o w t else w
    match e with
    | none =>
      if w.threw then
        let w := abortTx w t (some .abort)
        if o.throwTerminates then w else commitIfDone w
      else commitIfDone w
    | some e =>
      if w.threw then abortTx w t (some .abort)
      else if !w.canceled then abortTx w t (some e)
      else commitIfDone w

def runStep (p : Prog) (o : Opts) (w : World) : Step → World
  | .run i => runInstr p o w i
  | .cleanup => { w with txs := w.txs.map fun x =>
      if x.cleanup then
        { x with cleanup := false, st := if o.cleanupOnlyActive && x.st ≠ .active then x.st else .inactive }
      else x }
  | .after t e => afterEvent o w t e

def handler (p : Prog) (r : Nat) (error : Bool) : List Step :=
  match p.reqs[r]? with
  | none => []
  | some d => (if error then d.onError else d.onSuccess).map .run

/-- What a read/write transaction needs for undoing its changes. -/
def snapshot (p : Prog) (w : World) (t : Nat) : List (Nat × Store) :=
  match p.txs[t]? with
  | some d => if d.rw then d.scope.map fun n => (n, getStore w.stores n) else []
  | none => []

def runTask (p : Prog) (w : World) : Task → World
  | .start t => w.setTx t fun x => { x with started := true, before := snapshot p w t }
  | .deliver t r res =>
    let w := w.setTx t fun x => { x with
      reqs := x.reqs.filter (·.id ≠ r), st := if x.st = .inactive then .active else x.st }
    let (ev, e) := match res with | .err e => (Ev.error r e, some e) | v => (Ev.success r v, none)
    { w.say ev with threw := false, canceled := false, main := handler p r e.isSome ++ [.cleanup, .after t e] }
  | .aborted r => { w.say (.error r .abort) with main := handler p r true ++ [.cleanup] }
  | .complete t => (w.setTx t fun x => { x with st := .finished }).say (.complete t)
  | .abortEvent t e => w.say (.aborted t e)

/-- Transaction scheduling: no earlier, unfinished, overlapping transaction, unless both are read-only. -/
def canStart (p : Prog) (w : World) (x : Tx) : Bool :=
  (w.txs.takeWhile (·.id ≠ x.id)).all fun y =>
    decide (y.st = .finished) || (match p.txs[x.id]?, p.txs[y.id]? with
      | some a, some b => (!a.rw && !b.rw) || !(a.scope.any (b.scope.contains ·))
      | _, _ => true)

/-- "Asynchronously execute a request", from performing the operation to queuing its event. -/
def execute (p : Prog) (o : Opts) (w : World) (x : Tx) : Option World := do
  guard (x.started && x.st ≠ .finished)
  let r ← x.reqs.find? (·.result.isNone)
  let d ← p.reqs[r.id]?
  let (s, res) := perform d.op (getStore w.stores d.store)
  match o.failureDooms, x.st, res with
  | false, .committing, .err e => return abortTx w x.id (some e)
  | _, _, _ =>
    let w := { w with stores := setStore w.stores d.store s }
    let w := w.setTx x.id fun x => { x with
      doomed := x.doomed <|> (if x.st = .committing then res.error else none)
      reqs := x.reqs.map fun q => if q.id = r.id then { q with result := some res } else q }
    return w.queue [.deliver x.id r.id res]

/-- "Commit a transaction", in parallel: every request is processed, so write and queue the event.
A doomed transaction instead waits for the remaining events, and aborts. -/
def land (w : World) (x : Tx) : Option World := do
  guard (x.commits > 0 && x.reqs.all (·.result.isSome) && (x.doomed.isNone || (x.reqs.isEmpty && w.main.isEmpty)))
  let w := w.setTx x.id fun x => { x with commits := x.commits - 1 }
  if x.doomed.isSome then return abortTx w x.id x.doomed
  else if x.st = .committing then return (w.setTx x.id fun x => { x with before := [] }).queue [.complete x.id]
  else return w

def next (p : Prog) (o : Opts) (w : World) : List World :=
  let main := match w.main, w.tasks with
    | s :: main, _ => [runStep p o { w with main } s]
    | [], t :: tasks => [runTask p { w with tasks } t]
    | [], [] => []
  main ++ w.txs.flatMap fun x =>
    (if !x.startQueued && x.st ≠ .finished && canStart p w x then
      [(w.setTx x.id fun x => { x with startQueued := true }).queue [.start x.id]] else []) ++
    (execute p o w x).toList ++ (land w x).toList ++
    (if o.prose && x.started && x.st = .inactive && x.reqs.isEmpty && w.main.isEmpty then [commitTx o w x.id] else [])

def init (p : Prog) (stores : List (Nat × Store)) : World :=
  { stores, main := p.main.map .run ++ [.cleanup] }

inductive Reachable (p : Prog) (o : Opts) (stores : List (Nat × Store)) : World → Prop
  | init : Reachable p o stores (init p stores)
  | step {w w'} : Reachable p o stores w → w' ∈ next p o w → Reachable p o stores w'

end Idb.Tx
