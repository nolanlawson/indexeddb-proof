import Idb.Proofs.Counterexamples
import Idb.JoinedStatements
/-! # What goes wrong in the joined statements without each correction

The counterexamples use the small stores (`Backend.small`), so they refute the statements for those; the paths were
found by a breadth-first search over the model (see `research/OPTION-1-RESULTS.md`). As in `Idb.Proofs.Counterexamples`,
each one works for every value of the options it is not about. -/
namespace Idb.Tx.Counterexamples

/-- The part of `AddsUp` about the stores fails in this world. -/
def breaksAddsUp (p : Prog) (w : World) : Bool :=
  w.txs.all (·.st = .finished) && getStore w.stores 0 != getStore (replay p oneStore (w.serial p)).1 0

theorem not_addsUp {p o is} (hp : p.Scoped) (h : (run p o (init p oneStore) is).any (breaksAddsUp p) = true) : ¬ AddsUp o := by
  intro hn
  obtain ⟨w, l, h⟩ := run_any h
  simp only [breaksAddsUp, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  exact h.2 ((hn p oneStore w hp (.later .init l) h.1).1 0)

theorem scoped_of {p : Prog} (h : p.reqs.all (fun d => (p.txs[d.tx]?).all (d.store ∈ ·.scope)) = true) : p.Scoped := by
  intro d hd t ht
  have := List.all_eq_true.1 h d hd
  rw [ht] at this; simpa using this

theorem throwing_scoped : throwing.Scoped := scoped_of (by decide)
theorem abortingTwice_scoped : abortingTwice.Scoped := scoped_of (by decide)

/-- Part 2 needs `throwTerminates`, whichever way aborts are undone: `throwing` completes, but its write is gone. -/
theorem not_addsUp_of_throw {o : Opts} (h : o.throwTerminates = false) : ¬ AddsUp o := by
  obtain ⟨a, b, c, d, e, f⟩ := o; cases h
  apply not_addsUp (is := List.replicate 13 0) throwing_scoped
  cases a <;> cases b <;> cases d <;> cases e <;> cases f <;> decide

/-- Part 2 needs `cleanupOnlyActive` when aborts put back a copy: `abortingTwice` puts back `a`'s copy over `b`'s
committed write. With aborts that undo their own changes, as the spec says, it is not needed (`addsUp`). -/
theorem not_addsUp_of_snapshot {o : Opts} (h : o.cleanupOnlyActive = false) (hu : o.undoLog = false) : ¬ AddsUp o := by
  obtain ⟨a, b, c, d, e, f⟩ := o; cases h; cases hu
  apply not_addsUp (is := untilSecondAbort a ++ List.replicate 6 0) abortingTwice_scoped
  cases a <;> cases c <;> cases d <;> cases e <;> decide

/-- `store.put(1, 1); store.add(1, 2).onerror = () => tx.commit()`. The handler does not call `preventDefault()`. -/
def failingInHandler : Prog where
  txs := [writer]
  reqs := [{ tx := 0, store := 0, op := .put 1 1 }, { tx := 0, store := 0, op := .add 1 2, onError := [.commit 0] }]
  main := [.openTx 0, .place 0, .place 1]

theorem not_unhandledAborts {p o is js} (h : (run p o (init p oneStore) is).any (fun w =>
    (match w.main with | .after 0 (some _) :: _ => !w.canceled | _ => false) &&
    (run p o w js).any (·.log.contains (.complete 0))) = true) : ¬ UnhandledAborts o := by
  intro hn
  obtain ⟨w, l, h⟩ := run_any h
  rw [Bool.and_eq_true] at h
  obtain ⟨w', l', h'⟩ := run_any h.2
  obtain ⟨hm, -⟩ := h
  split at hm
  · rename_i e main hm'
    exact hn p oneStore w w' 0 e main (.later .init l) hm' (by simpa using hm) l' (by simpa using h')
  · cases hm

/-- **The fifth correction.** Part 3 fails for the four corrected options without `eventDooms`: `commit()` in the error
handler lets the transaction complete, though nobody called `preventDefault()`. -/
theorem not_unhandledAborts_of_event {o : Opts} (h : o.eventDooms = false) : ¬ UnhandledAborts o := by
  obtain ⟨a, b, c, d, e, f⟩ := o; cases h
  apply not_unhandledAborts (p := failingInHandler) (is := List.replicate 14 0) (js := [0, 0, 0])
  cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> decide

/-- Part 3 also needs `failureDooms` (#242): `failingBeforeCommit` commits before the error event fires. -/
theorem not_unhandledAborts_of_failure {o : Opts} (h : o.failureDooms = false) : ¬ UnhandledAborts o := by
  obtain ⟨a, b, c, d, e, f⟩ := o; cases h
  apply not_unhandledAborts (p := failingBeforeCommit) (is := [0,0,0,0,0,0,0,0,1,0,0,0,0,0]) (js := [0, 0, 0])
  cases a <;> cases b <;> cases c <;> cases e <;> cases f <;> decide

/-! ## Undoing the changes is not putting back a copy

To show that a world cannot be reached, list every world that can: `explore` collects worlds until nothing new turns
up, and `closed` checks that the list is closed under steps. -/

def explore (p : Prog) (o : Opts) : Nat → List World → List World → List World
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | n + 1, w :: todo, seen =>
    let new := (next p o w).filter (!seen.contains ·)
    explore p o n (todo ++ new) (seen ++ new)

def closed (p : Prog) (o : Opts) (L : List World) : Bool := L.all fun w => (next p o w).all (L.contains ·)

theorem reachable_mem {p o stores L} (hi : L.contains (init p stores) = true) (hc : closed p o L = true) {w}
    (h : Reachable p o stores w) : L.contains w = true := by
  induction h with
  | init => exact hi
  | step _ hw ih =>
    have := List.all_eq_true.1 hc _ (List.elem_iff.1 ih)
    exact List.all_eq_true.1 this _ hw

set_option maxHeartbeats 0 in
/-- Without `cleanupOnlyActive`, the two ways of undoing differ: in `abortingTwice`, putting back `a`'s copy erases
`b`'s write, and undoing `a`'s changes (none) does not. -/
theorem not_sameUndo {o : Opts} (h : o.cleanupOnlyActive = false) : ¬ SameUndo o := by
  intro hn
  obtain ⟨a, b, c, d, e, f⟩ := o; cases h
  have k : (let L := explore abortingTwice ⟨a, false, c, d, e, true⟩ 400 [init abortingTwice oneStore] [init abortingTwice oneStore]
      L.contains (init abortingTwice oneStore) && closed abortingTwice ⟨a, false, c, d, e, true⟩ L &&
      (run abortingTwice ⟨a, false, c, d, e, false⟩ (init abortingTwice oneStore) (untilSecondAbort a ++ List.replicate 6 0)).any
        (!L.contains ·)) = true := by
    cases a <;> cases c <;> cases d <;> cases e <;> decide +kernel
  simp only [Bool.and_eq_true] at k
  obtain ⟨⟨k0, k1⟩, k2⟩ := k
  obtain ⟨w, l, hw⟩ := run_any k2
  have hr := (hn abortingTwice oneStore w abortingTwice_scoped (by decide)).2 (.later .init l)
  have := reachable_mem k0 k1 hr
  simp_all

theorem literal_not_addsUp : ¬ AddsUp literal := not_addsUp_of_throw rfl
theorem amended_not_unhandledAborts : ¬ UnhandledAborts amended := not_unhandledAborts_of_event rfl
theorem literal_not_unhandledAborts : ¬ UnhandledAborts literal := not_unhandledAborts_of_failure rfl

#print axioms not_addsUp_of_throw
#print axioms not_addsUp_of_snapshot
#print axioms not_unhandledAborts_of_event
#print axioms not_unhandledAborts_of_failure
#print axioms not_sameUndo

end Idb.Tx.Counterexamples
