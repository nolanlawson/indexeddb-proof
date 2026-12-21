import Idb.Proofs.View
/-! # What one step can do to one transaction, and what stays true of it

`Act` lists everything a step of the model can do to a transaction, with the facts known at that moment.
`TxOk` is the inductive invariant for one transaction. It holds under every choice of options: clauses that need an
amendment say so. That `next` really is made of `Act`s is proved in `Invariant.lean`. -/
namespace Idb.Tx
variable [Backend]

def Task.isEnd : Task → Bool | .complete _ | .abortEvent .. => true | _ => false

section
variable {t r res e}
@[simp] theorem isEnd_start : (Task.start t).isEnd = false := rfl
@[simp] theorem isEnd_deliver : (Task.deliver t r res).isEnd = false := rfl
@[simp] theorem isEnd_complete : (Task.complete t).isEnd = true := rfl
@[simp] theorem isEnd_abortEvent : (Task.abortEvent t e).isEnd = true := rfl
end

def Tx.cleaned (o : Opts) (x : Tx) : Tx :=
  if x.cleanup then
    { x with cleanup := false, st := if o.cleanupOnlyActive && x.st ≠ .active then x.st else .inactive }
  else x

/-- `j` is what is remembered for undoing. -/
def Tx.executed (x : Tx) (r : Nat) (res : Res) (j : List (Nat × Backend.Change)) : Tx := { x with
  journal := j ++ x.journal, ran := x.ran ++ [(r, res)]
  doomed := x.doomed <|> (if x.st = .committing then res.error else none)
  reqs := x.reqs.map fun q => if q.id = r then { q with result := some res } else q }

def Tx.delivered (x : Tx) (r : Nat) : Tx := { x with
  reqs := x.reqs.filter (·.id ≠ r), st := if x.st = .inactive then .active else x.st }

/-- `Act p o C E S S' x T L x' T' L'`: a step can take a transaction from `x`, with queued tasks `T` and logged endings `L`,
to `x'`, `T'` and `L'`, while the stores go from `S` to `S'`. The stores are only described for a start and an abort.
`C` says that the transaction may start, and `E` is the error whose event is being dispatched to it after the step, if
any (for `commit()` in an error handler). -/
inductive Act (p : Prog) (o : Opts) (C : Prop) (E : Option Err) (S S' : Stores) (x : Tx) : List Task → List Ev → Tx → List Task → List Ev → Prop
  | same {T L} : Act p o C E S S' x T L x T L
  | place {T L} (r d td) : x.st = .active → p.reqs[r]? = some d → d.tx = x.id → p.txs[x.id]? = some td →
      (td.rw = true ∨ Backend.isRead d.op = true) →
      Act p o C E S S' x T L { x with reqs := x.reqs ++ [{ id := r }], placed := x.placed ++ [r] } T L
  | commit {T L} (e : Option Err) : (e.isSome → x.started = true) → e = (if o.eventDooms && x.started then E else none) → x.st = .active ∨ (x.st = .inactive ∧ x.reqs = [] ∧ e = none) → Act p o C E S S' x T L (x.committed o e) T L
  | deactivate {T L} : x.st = .active → x.cleanup = false → E = none → Act p o C E S S' x T L { x with st := .inactive } T L
  /-- the end of an error event whose handler called `commit()` -/
  | settle {T L} (d : Option Err) : x.pending.isSome → (x.doomed.isSome → d.isSome) → E = none →
      Act p o C E S S' x T L { x with pending := none, doomed := d } T L
  /-- by script, by a handler that threw, by an error nobody prevented, or by a request that failed too late -/
  | abort {T L} (e) : x.st = .active ∨ x.st = .inactive ∨
        (x.st = .committing ∧ x.started = true ∧ ∃ q ∈ x.reqs, q.result = none) →
      S' = undone o x S → Act p o C E S S' x T L x.aborted (abortTasks T x.id e) L
  /-- a doomed transaction aborts instead of completing -/
  | landAbort {T L} (e) : 0 < x.commits → x.doomed.isSome → x.st ≠ .finished → S' = undone o x S →
      Act p o C E S S' x T L { x with commits := x.commits - 1 }.aborted (abortTasks T x.id e) L
  /-- the missing `return` in "fire a success event" -/
  | abortCommit {T L} (e) : x.st = .active → x.cleanup = false → x.reqs = [] → o.throwTerminates = false → E = none →
      S' = undone o x S → Act p o C E S S' x T L (x.aborted.committed o none) (abortTasks T x.id e) L
  | cleanup {T L} : Act p o C E S S' x T L (x.cleaned o) T L
  | queueStart {T L} : C → x.startQueued = false → x.st ≠ .finished →
      Act p o C E S S' x T L { x with startQueued := true } (T ++ [.start x.id]) L
  | start {T L} (before : List (Nat × Store)) : x.cleanup = false →
      before = [] ∨ (∃ d, p.txs[x.id]? = some d ∧ before.map (·.1) = d.scope) →
      (∀ d, p.txs[x.id]? = some d → d.rw = true → before = d.scope.map fun n => (n, getStore S n)) →
      (∀ d, p.txs[x.id]? = some d → d.rw = false → before = []) → S' = S →
      Act p o C E S S' x (.start x.id :: T) L { x with started := true, before } T L
  | deliver {T L} (r res) : x.cleanup = false → Act p o C E S S' x (.deliver x.id r res :: T) L (x.delivered r) T L
  | complete {T L} : x.cleanup = false →
      Act p o C E S S' x (.complete x.id :: T) L { x with st := .finished } T (.complete x.id :: L)
  | abortEvent {T L} (e) : x.cleanup = false → Act p o C E S S' x (.abortEvent x.id e :: T) L x T (.aborted x.id e :: L)
  | execute {T L} (r res j) : x.started = true → x.st ≠ .finished → (∃ q ∈ x.reqs, q.id = r ∧ q.result = none ∧ x.reqs.find? (·.result.isNone) = some q) →
      (∃ d, p.reqs[r]? = some d ∧ (Backend.isRead d.op = true → j = []) ∧ ∀ c ∈ j, c.1 = d.store) →
      Act p o C E S S' x T L (x.executed r res j) (T ++ [.deliver x.id r res]) L
  | landComplete {T L} : 0 < x.commits → x.pending = none → x.st = .committing → x.doomed = none → (∀ q ∈ x.reqs, q.result.isSome) →
      Act p o C E S S' x T L { x with commits := x.commits - 1, before := [], journal := [] } (T ++ [.complete x.id]) L
  /-- a leftover run of "commit a transaction" that finds the transaction not committing -/
  | landNothing {T L} : 0 < x.commits → x.st ≠ .committing → Act p o C E S S' x T L { x with commits := x.commits - 1 } T L

structure TxOk (p : Prog) (o : Opts) (x : Tx) (T : List Task) (L : List Ev) : Prop where
  -- Until the task that created it ends, a transaction has done nothing.
  newNotStarted : x.cleanup = true → x.started = false
  newSt : x.cleanup = true → x.st ≠ .inactive
  newReqs : x.cleanup = true → x.st ≠ .finished → ∀ q ∈ x.reqs, q.result = none
  -- It is started by one task.
  starts : T.count (.start x.id) + x.started.toNat = x.startQueued.toNat
  notStarted : x.started = false → x.before = [] ∧ ∀ r res, Task.deliver x.id r res ∉ T
  committing : x.st = .committing → 0 < x.commits ∨ Task.complete x.id ∈ T
  -- Once its complete event is queued, it is over: nothing can fail, run or be placed any more.
  completed : Task.complete x.id ∈ T ∨ Ev.complete x.id ∈ L →
    x.doomed = none ∧ (∀ q ∈ x.reqs, q.result.isSome) ∧
    ((x.cleanup = false ∧ (x.st = .committing ∨ x.st = .finished)) ∨
     (x.reqs = [] ∧ (∀ r res, Task.deliver x.id r res ∉ T) ∧ x.st ≠ .active))
  doomedSt : x.doomed.isSome → x.cleanup = false ∧ (x.st = .committing ∨ x.st = .finished)
  pendingSt : x.pending.isSome → x.started = true ∧ (x.st = .committing) ∧ Task.complete x.id ∉ T ∧ Ev.complete x.id ∉ L
  dooms : o.failureDooms = true → x.st = .committing → ∀ q ∈ x.reqs, ∀ e, q.result = some (.err e) → x.doomed.isSome
  -- No abort event is queued behind a complete event, unless it is all over.
  order : T.Pairwise (fun a b => a = .complete x.id → ∀ e, b ≠ .abortEvent x.id e) ∨
    (x.st = .finished ∧ x.cleanup = false)
  known : ∀ q ∈ x.reqs, ∃ d td, p.reqs[q.id]? = some d ∧ d.tx = x.id ∧ p.txs[x.id]? = some td
  before : x.before = [] ∨ ∃ d, p.txs[x.id]? = some d ∧ x.before.map (·.1) = d.scope
  -- A processed request still has its event coming.
  delivered : o.cleanupOnlyActive = true → x.st ≠ .finished → ∀ q ∈ x.reqs, q.result.isSome →
    ∃ res, Task.deliver x.id q.id res ∈ T
  -- Endings queued and logged, and commits under way, add up to at most one.
  open_ : o.cleanupOnlyActive = true → o.throwTerminates = true → x.st = .active ∨ x.st = .inactive →
    T.countP Task.isEnd + L.length + x.commits = 0
  ending : o.cleanupOnlyActive = true → o.throwTerminates = true → x.st = .committing →
    T.countP Task.isEnd + L.length + x.commits = 1
  ended : o.cleanupOnlyActive = true → o.throwTerminates = true → x.st = .finished →
    T.countP Task.isEnd + L.length ≤ 1

theorem complete_abortTasks {t T e} : Task.complete t ∈ abortTasks T t e ↔ Task.complete t ∈ T := by
  simp [abortTasks, Task.notDeliver]

theorem deliver_abortTasks {t T e r res} : Task.deliver t r res ∉ abortTasks T t e := by
  simp [abortTasks, Task.notDeliver]

theorem start_abortTasks {t T e} : (abortTasks T t e).count (.start t) = T.count (.start t) := by
  simp only [abortTasks, List.count_append]
  rw [List.count_filter (by rfl)]; simp

theorem isEnd_abortTasks {t T e} : (abortTasks T t e).countP Task.isEnd = T.countP Task.isEnd + 1 := by
  simp only [abortTasks, List.countP_append, List.countP_filter]
  congr 1
  · congr 1; funext a; cases a <;> rfl

theorem order_abortTasks {t T e} (h : Task.complete t ∉ T) :
    (abortTasks T t e).Pairwise (fun a b => a = .complete t → ∀ e, b ≠ .abortEvent t e) := by
  apply List.Pairwise.imp_of_mem (R := fun _ _ => True)
  · intro a b ha _ _ hc; subst hc; exact absurd (complete_abortTasks.1 ha) h
  · exact List.pairwise_of_forall (fun _ _ => trivial)

theorem firstError_none {rs : List Req} (h : ∀ q ∈ rs, q.result = none) : firstError rs = none := by
  simp only [firstError, List.findSome?_eq_none_iff]; intro q hq; simp [h q hq]

theorem firstError_some {rs : List Req} {q e} (hq : q ∈ rs) (h : q.result = some (.err e)) :
    (firstError rs).isSome := by
  simp only [firstError, List.findSome?_isSome_iff]; exact ⟨q, hq, by simp [h, Result.error]⟩

theorem TxOk.new (p o t) : TxOk p o { id := t } [] [] := by constructor <;> simp

set_option maxHeartbeats 1000000 in
theorem TxOk.act {p o C E S S' x T L x' T' L'} (h : TxOk p o x T L) (a : Act p o C E S S' x T L x' T' L') :
    TxOk p o x' T' L' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  cases a with
  | same => constructor <;> assumption
  | place r d td => constructor <;> grind
  | commit e _ =>
    have := @firstError_none _ x.reqs
    have := @firstError_some _ x.reqs
    constructor <;> simp only [Tx.committed] <;> grind
  | deactivate | settle => constructor <;> grind
  | cleanup => simp only [Tx.cleaned]; split <;> constructor <;> grind
  | abort e hs | landAbort e hc hd hs =>
    have a1 := @complete_abortTasks _ x.id T e
    have a2 := @deliver_abortTasks _ x.id T e
    have a3 := @start_abortTasks _ x.id T e
    have a4 := @isEnd_abortTasks _ x.id T e
    have a5 := @order_abortTasks _ x.id T e
    simp only [Tx.aborted]
    constructor <;> simp only [List.mem_map] <;> grind
  | abortCommit e =>
    have a1 := @complete_abortTasks _ x.id T e
    have a2 := @deliver_abortTasks _ x.id T e
    have a3 := @start_abortTasks _ x.id T e
    have a5 := @order_abortTasks _ x.id T e
    simp only [Tx.aborted, Tx.committed]
    constructor <;> simp only [List.mem_map] <;> grind [firstError]
  | queueStart => constructor <;> simp [List.pairwise_append, List.countP_append, -List.countP_eq_zero, -Nat.add_eq_zero_iff] <;> grind
  | start b =>
    have := x.startQueued.toNat_le
    cases hs : x.started <;> constructor <;>
      simp_all [-List.countP_eq_zero, -Nat.add_eq_zero_iff] <;> grind
  | complete =>
    constructor <;> cases hst : x.st <;>
      simp_all [List.countP_cons, -List.countP_eq_zero, -Nat.add_eq_zero_iff] <;> grind
  | deliver r res | abortEvent e =>
    constructor <;> simp_all [Tx.delivered, List.countP_cons, -List.countP_eq_zero, -Nat.add_eq_zero_iff] <;> grind
  | execute r res j =>
    constructor <;> simp [List.pairwise_append, List.countP_append, Tx.executed, -List.countP_eq_zero, -Nat.add_eq_zero_iff] <;>
      grind [Result.error]
  | landComplete =>
    have : x.cleanup = true → x.reqs = [] := fun hc => by
      rw [List.eq_nil_iff_forall_not_mem]; intro q hq
      have := h3 hc (by simp_all) q hq; simp_all
    constructor <;> simp [List.pairwise_append, List.countP_append, -List.countP_eq_zero, -Nat.add_eq_zero_iff] <;> grind
  | landNothing => constructor <;> grind

#print axioms TxOk.act
end Idb.Tx
