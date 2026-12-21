import Idb.Tx
/-! # What is claimed about transactions

Only statements, so that they can be reviewed without reading proofs. The proofs are in `Idb/Proofs/`.
All of them are about every program, every initial content and every schedule of the model in `Idb/Tx.lean`. -/
namespace Idb.Tx
variable [Backend]

abbrev Stores := List (Nat × Store)

/-- `w'` can follow `w`, in any number of steps. -/
inductive Later (p : Prog) (o : Opts) : World → World → Prop
  | refl (w) : Later p o w w
  | step {w w' w''} : Later p o w w' → w'' ∈ next p o w' → Later p o w w''

def isEnding (t : Nat) : Ev → Bool
  | .complete t' => t' = t
  | .aborted t' _ => t' = t
  | _ => false

/-- A transaction gets at most one `complete` or `abort` event. -/
def OneEnding (o : Opts) : Prop :=
  ∀ p stores w t, Reachable p o stores w → (w.log.filter (isEnding t)).length ≤ 1

/-- If a request fails, and its transaction is committing before its error event fires, the transaction never completes. -/
def FailureAborts (o : Opts) : Prop :=
  ∀ p stores w w' t x q e, Reachable p o stores w → w.tx t = some x → x.st = .committing →
    q ∈ x.reqs → q.result = some (.err e) → Later p o w w' → Ev.complete t ∉ w'.log

/-- After `commit()`, a transaction never becomes active or inactive again. -/
def CommitIsFinal (o : Opts) : Prop :=
  ∀ p stores w w' t x x', Reachable p o stores w → w.tx t = some x → x.st = .committing →
    Later p o w w' → w'.tx t = some x' → x'.st = .committing ∨ x'.st = .finished

/-- When nothing more can happen, every transaction has finished. -/
def NothingStuck (o : Opts) : Prop :=
  ∀ p stores w x, Reachable p o stores w → next p o w = [] → x ∈ w.txs → x.st = .finished

def overlap (a b : TxDef) : Prop := ∃ n, n ∈ a.scope ∧ n ∈ b.scope

/-- Two transactions that share a store never run at the same time, unless both are read-only. -/
def Exclusive (o : Opts) : Prop :=
  ∀ p stores w x y a b, Reachable p o stores w → x ∈ w.txs → y ∈ w.txs → x.id ≠ y.id →
    p.txs[x.id]? = some a → p.txs[y.id]? = some b → overlap a b → (a.rw ∨ b.rw) →
    x.started → y.started → x.st = .finished ∨ y.st = .finished

/-- Requests only touch stores in their transaction's scope. `transaction.objectStore()` ensures this in the spec. -/
def Prog.Scoped (p : Prog) : Prop :=
  ∀ d ∈ p.reqs, ∀ t, p.txs[d.tx]? = some t → d.store ∈ t.scope

/-- Aborting undoes everything: if a transaction is started at `w`, having done nothing yet, and an abort event for it
is queued or logged by `w'` at the step where it finishes, its stores are then as they were at `w`. -/
def AbortRestores (o : Opts) : Prop :=
  ∀ p stores w w₁ w₂ t x x₁ x₂ d n e, p.Scoped → (stores.map (·.1)).Nodup → Reachable p o stores w →
    w.tx t = some x → x.started = true → x.st ≠ .finished → (∀ q ∈ x.reqs, q.result = none) →
    (∀ r res, Task.deliver t r res ∉ w.tasks) → x.before.isEmpty = false →
    (∀ s ∈ x.before, getStore w.stores s.1 = s.2) →
    p.txs[t]? = some d → d.rw = true → n ∈ d.scope →
    Later p o w w₁ → w₁.tx t = some x₁ → x₁.st ≠ .finished →
    w₂ ∈ next p o w₁ → w₂.tx t = some x₂ → x₂.st = .finished → Task.abortEvent t e ∈ w₂.tasks →
    getStore w₂.stores n = getStore w.stores n

end Idb.Tx
