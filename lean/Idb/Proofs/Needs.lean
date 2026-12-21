import Idb.Proofs.OneEnding
import Idb.Proofs.FailureAborts
import Idb.Proofs.NothingStuck
import Idb.Proofs.AbortRestores
import Idb.Proofs.Counterexamples
/-! # What each amendment buys

Exactly which options each statement needs. An option that is not mentioned does not matter. -/
namespace Idb.Tx
open Counterexamples

theorem oneEnding_iff (o : Opts) : OneEnding o ↔ o.cleanupOnlyActive = true ∧ o.throwTerminates = true :=
  ⟨fun h => ⟨by simpa using fun e => not_oneEnding_of_cleanup e h, by simpa using fun e => not_oneEnding_of_throw e h⟩,
   fun h => oneEnding h.1 h.2⟩

theorem failureAborts_iff (o : Opts) : FailureAborts o ↔ o.failureDooms = true :=
  ⟨fun h => by simpa using fun e => not_failureAborts e h, failureAborts⟩

theorem commitIsFinal_iff (o : Opts) : CommitIsFinal o ↔ o.cleanupOnlyActive = true :=
  ⟨fun h => by simpa using fun e => not_commitIsFinal e h, commitIsFinal⟩

theorem nothingStuck_iff (o : Opts) : NothingStuck o ↔ o.prose = true ∧ o.cleanupOnlyActive = true :=
  ⟨fun h => ⟨by simpa using fun e => not_nothingStuck_of_prose e h, by simpa using fun e => not_nothingStuck_of_cleanup e h⟩,
   fun h => nothingStuck h.2 h.1⟩

theorem exclusive_iff (o : Opts) : Exclusive o ↔ o.cleanupOnlyActive = true :=
  ⟨fun h => by simpa using fun e => not_exclusive e h, exclusive⟩

theorem onlyOwnWrites_iff (o : Opts) (hu : o.undoLog = false) : OnlyOwnWrites o ↔ o.cleanupOnlyActive = true :=
  ⟨fun h => by simpa using fun e => not_onlyOwnWrites e hu h, onlyOwnWrites hu⟩

/-- No amendment matters. -/
theorem abortRestores_always : ∀ o : Opts, o.undoLog = false → AbortRestores o ∧ AbortRestoresFromStart o :=
  fun _ h => ⟨abortRestores h, abortRestoresFromStart h⟩

/-! ## `AbortRestores` is not empty -/

/-- `store.put(1, 1).onsuccess = () => tx.abort()` -/
def undoing : Prog where
  txs := [writer]
  reqs := [{ tx := 0, store := 0, op := .put 1 1, onSuccess := [.abort 0] }]
  main := [.openTx 0, .place 0]

/-- A run that meets every hypothesis of `AbortRestores`, and in which the abort really undoes a write. -/
theorem abortRestores_example : ∃ w w₁ w₂ x x₁ x₂, undoing.Scoped ∧ Reachable undoing amended oneStore w ∧
    w.tx 0 = some x ∧ x.started = true ∧ x.st ≠ .finished ∧ (∀ q ∈ x.reqs, q.result = none) ∧
    (∀ r res, Task.deliver 0 r res ∉ w.tasks) ∧ x.before.isEmpty = false ∧ (∀ s ∈ x.before, getStore w.stores s.1 = s.2) ∧
    Later undoing amended w w₁ ∧ w₁.tx 0 = some x₁ ∧ x₁.st ≠ .finished ∧ w₂ ∈ next undoing amended w₁ ∧
    w₂.tx 0 = some x₂ ∧ x₂.st = .finished ∧ Task.abortEvent 0 none ∈ w₂.tasks ∧
    w₁.stores = [(0, [(1, 1)])] ∧ w₂.stores = [(0, [])] := by
  have h : (run undoing amended (init undoing oneStore) [0,0,0,0,0]).any (fun w =>
      ((w.tx 0).any fun x => x.started = true ∧ x.st ≠ .finished ∧ (∀ q ∈ x.reqs, q.result = none) ∧
        x.before.isEmpty = false ∧ (∀ s ∈ x.before, getStore w.stores s.1 = s.2)) && w.tasks = [] &&
      (run undoing amended w [0,0]).any fun w₁ => w₁.stores = [(0, [(1, 1)])] &&
        ((w₁.tx 0).any (·.st ≠ .finished)) && (next undoing amended w₁).any fun w₂ => w₂.stores = [(0, [])] &&
          (w₂.tx 0).any (·.st = .finished) && Task.abortEvent 0 none ∈ w₂.tasks) = true := by decide
  obtain ⟨w, l, h⟩ := run_any h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨x, hx, hx'⟩ := any_some h1
  obtain ⟨w₁, l₁, h3⟩ := run_any h3
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h3 hx'
  obtain ⟨⟨h3, h4⟩, w₂, hw, ⟨h5, h6⟩, h7⟩ := h3
  obtain ⟨x₁, hx₁, h4⟩ := any_some h4
  obtain ⟨x₂, hx₂, h6⟩ := any_some h6
  obtain ⟨a, b, c, d, e⟩ := hx'
  refine ⟨w, w₁, w₂, x, x₁, x₂, ?_, .later .init l, hx, a, b, c, by simp [h2], d, e, l₁, hx₁, by simpa using h4, hw, hx₂,
    by simpa using h6, h7, h3, h5⟩
  intro r hr t ht
  simp only [undoing, List.mem_singleton] at hr; subst hr
  cases ht; simp [writer]

#print axioms abortRestores_example
#print axioms oneEnding_iff
#print axioms failureAborts_iff
#print axioms commitIsFinal_iff
#print axioms nothingStuck_iff
#print axioms exclusive_iff
#print axioms onlyOwnWrites_iff
#print axioms abortRestores_always
end Idb.Tx
