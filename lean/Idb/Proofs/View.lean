import Idb.Statements
/-! # What one transaction sees

A step changes at most a few things about one transaction. To keep the proofs small, a world is looked at through
one transaction `t` at a time: its record `w.tx t`, its queued tasks `w.tasksOf t`, and its logged endings
`w.endingsOf t`. The lemmas here say how the primitive operations of the model change these three. -/
namespace Idb.Tx
variable [Backend]

def Task.about (t : Nat) : Task → Bool
  | .start t' | .deliver t' _ _ | .complete t' | .abortEvent t' _ => t' = t
  | .aborted _ => false

def World.tasksOf (w : World) (t : Nat) : List Task := w.tasks.filter (Task.about t)
def World.endingsOf (w : World) (t : Nat) : List Ev := w.log.filter (isEnding t)
def World.ids (w : World) : List Nat := w.txs.map (·.id)

def Task.notDeliver : Task → Bool | .deliver .. => false | _ => true

/-- What `abortTx` does to the transaction, to its tasks, and to the stores. -/
def Tx.aborted (x : Tx) : Tx := { x with
  st := .finished, before := [], journal := [], pending := none, ran := [], dead := true, reqs := x.reqs.map fun r => { r with result := some (r.result.getD (.err .abort)) } }
def abortTasks (T : List Task) (t : Nat) (e : Option Err) : List Task := T.filter Task.notDeliver ++ [.abortEvent t e]
def restore (before : List (Nat × Store)) (S : Stores) : Stores := before.foldl (fun s (n, old) => setStore s n old) S

/-- What an abort makes of the stores. -/
def undone (o : Opts) (x : Tx) (S : Stores) : Stores := if o.undoLog then undo x.journal S else restore x.before S

/-- What `commitTx` does to the transaction; `e` is the error whose event is being dispatched. -/
def Tx.committed (o : Opts) (e : Option Err) (x : Tx) : Tx := { x with
  st := .committing, commits := x.commits + 1
  doomed := x.doomed <|> (if o.failureDooms then firstError x.reqs else none)
  pending := e }

/-- The `e` of `Tx.committed`. -/
def lateError (o : Opts) (w : World) (x : Tx) : Option Err := if o.eventDooms && x.started then dispatching w x.id else none

theorem tx_id {w : World} {t x} (h : w.tx t = some x) : x.id = t := by
  simpa using List.find?_some h

theorem tx_mem {w : World} {t x} (h : w.tx t = some x) : x ∈ w.txs := List.mem_of_find?_eq_some h

theorem mem_tx {w : World} {x} (hn : w.ids.Nodup) (h : x ∈ w.txs) : w.tx x.id = some x := by
  suffices ∀ l : List Tx, (l.map (·.id)).Nodup → x ∈ l → l.find? (·.id = x.id) = some x from this w.txs hn h
  intro l
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, List.find?_cons]
    grind

theorem tx_none {w : World} {t} : w.tx t = none ↔ t ∉ w.ids := by
  simp [World.tx, World.ids]

section setTx
variable {w : World} {t t' : Nat} {f : Tx → Tx}

theorem tx_setTx (hf : ∀ x, (f x).id = x.id) :
    (w.setTx t f).tx t' = if t' = t then (w.tx t).map f else w.tx t' := by
  suffices ∀ l : List Tx, (l.map fun x => if x.id = t then f x else x).find? (·.id = t') =
      if t' = t then (l.find? (·.id = t)).map f else l.find? (·.id = t') from this w.txs
  intro l
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.find?_cons, ih]
    grind

theorem tx_setTx_some {x} (hx : w.tx t = some x) (hf : ∀ x, (f x).id = x.id) :
    (w.setTx t f).tx t' = if t' = t then some (f x) else w.tx t' := by
  rw [tx_setTx hf, hx]; rfl

theorem ids_setTx (hf : ∀ x, (f x).id = x.id) : (w.setTx t f).ids = w.ids := by
  simp only [World.setTx, World.ids, List.map_map]
  apply List.map_congr_left; intro x _; simp only [Function.comp]; split <;> simp [hf]

@[simp] theorem tasks_setTx : (w.setTx t f).tasks = w.tasks := rfl
@[simp] theorem log_setTx : (w.setTx t f).log = w.log := rfl
@[simp] theorem main_setTx : (w.setTx t f).main = w.main := rfl
@[simp] theorem stores_setTx : (w.setTx t f).stores = w.stores := rfl
end setTx

/-- `abortTx`, seen from every transaction. -/
theorem abortTx_view {w : World} {t x} (o : Opts) (e : Option Err) (h : w.tx t = some x) (hs : x.st ≠ .finished) :
    let w' := abortTx o w t e
    w'.main = w.main ∧ w'.ids = w.ids ∧ w'.stores = undone o x w.stores ∧
    (∀ t', w'.tx t' = if t' = t then some x.aborted else w.tx t') ∧
    (∀ t', w'.tasksOf t' = if t' = t then abortTasks (w.tasksOf t) t e else w.tasksOf t') ∧
    (∀ t', w'.endingsOf t' = w.endingsOf t') := by
  simp only [abortTx, h, hs, ite_false]
  refine ⟨rfl, ?_, rfl, fun t' => ?_, fun t' => ?_, fun _ => rfl⟩
  · exact ids_setTx (w := { w with stores := _, tasks := _ }) (fun _ => rfl)
  · refine (tx_setTx (by intro _; rfl)).trans ?_
    show (if t' = t then (w.tx t).map _ else w.tx t') = _
    rw [h]; rfl
  · simp only [World.tasksOf, World.queue, World.setTx, List.filter_append, List.filter_filter, abortTasks]
    by_cases ht : t' = t
    · subst ht
      simp only [ite_true]
      congr 1
      · apply List.filter_congr; intro a _; cases a <;> simp [Task.about, Task.notDeliver]
      · have : (x.reqs.map fun q => Task.aborted q.id).filter (Task.about t') = [] := by
          simp [List.filter_eq_nil_iff, Task.about]
        rw [this]; simp [Task.about]
    · simp only [ht, ite_false]
      have h1 : (x.reqs.map fun q => Task.aborted q.id).filter (Task.about t') = [] := by
        simp [List.filter_eq_nil_iff, Task.about]
      have h2 : ([Task.abortEvent t e]).filter (Task.about t') = [] := by simp [Task.about]; omega
      rw [h1, h2, List.append_nil, List.append_nil]
      apply List.filter_congr; intro a _; cases a <;> simp [Task.about] <;> grind

/-- `commitTx`, seen from every transaction. -/
theorem commitTx_view {w : World} {t x} (o : Opts) (h : w.tx t = some x) :
    let w' := commitTx o w t
    w'.main = w.main ∧ w'.ids = w.ids ∧ w'.stores = w.stores ∧
    (∀ t', w'.tx t' = if t' = t then some (x.committed o (lateError o w x)) else w.tx t') ∧
    w'.tasks = w.tasks ∧ w'.log = w.log := by
  simp only [commitTx, h]
  refine ⟨rfl, ids_setTx (fun _ => rfl), rfl, fun t' => ?_, rfl, rfl⟩
  refine (tx_setTx (by intro _; rfl)).trans ?_
  rw [h]; cases tx_id h; rfl

theorem lateError_some {o w x} (h : (lateError o w x).isSome) : ∃ e, .after x.id e ∈ w.main := by
  simp only [lateError] at h
  split at h
  · obtain ⟨s, hs, h⟩ := List.findSome?_isSome_iff.1 h
    split at h
    · split at h
      · rename_i e; subst e; exact ⟨_, hs⟩
      · simp at h
    · simp at h
  · simp at h

theorem lateError_idle {o w x} (h : w.main = []) : lateError o w x = none := by
  simp [lateError, dispatching, h]

#print axioms abortTx_view
#print axioms commitTx_view
end Idb.Tx
