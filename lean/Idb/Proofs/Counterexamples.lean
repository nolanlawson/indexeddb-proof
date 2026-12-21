import Idb.Proofs.Run
import Idb.Proofs.AbortRestores
/-! # What goes wrong without each amendment

Each counterexample is a program with a path through the model. The option it is about is off; it works for every value
of the others. So these are not accidents of `literal`: only the missing amendment repairs them.

In the paths, 0 mostly means that the main thread or the next task runs, and the queue order does the rest. -/
namespace Idb.Tx.Counterexamples

/-- One empty store. All transactions are read/write on it. -/
def oneStore : Stores := [(0, ([] : Small.Store))]
def writer : TxDef := { scope := [0], rw := true }

/-! ## `throwTerminates` -/

/-- `tx = db.transaction(); store.put(1, 1).onsuccess = () => { throw }` -/
def throwing : Prog where
  txs := [writer]
  reqs := [{ tx := 0, store := 0, op := .put 1 1, onSuccess := [.throw] }]
  main := [.openTx 0, .place 0]

/-- The transaction gets an abort event, and then a complete event, although its write was undone. -/
theorem abort_then_complete (o : Opts) (h : o.throwTerminates = false) :
    ∃ w, Reachable throwing o oneStore w ∧
      w.log = [.complete 0, .aborted 0 (some .abort), .success 0 .ok] ∧ w.stores = [(0, [])] := by
  obtain ⟨a, b, c, d, e, f⟩ := o; cases h
  have : (run throwing ⟨a, b, false, d, e, f⟩ (init throwing oneStore) (List.replicate 13 0)).any (fun w =>
      w.log = [.complete 0, .aborted 0 (some .abort), .success 0 .ok] ∧ w.stores = [(0, [])]) = true := by
    cases a <;> cases b <;> cases d <;> cases e <;> cases f <;> decide
  obtain ⟨w, h1, h2⟩ := run_any this
  exact ⟨w, .later .init h1, by simpa using h2⟩

theorem not_oneEnding_of_throw {o : Opts} (h : o.throwTerminates = false) : ¬ OneEnding o := fun hn => by
  obtain ⟨w, hr, hl, -⟩ := abort_then_complete o h
  have := hn _ _ w 0 hr
  rw [hl] at this; revert this; decide

/-! ## `cleanupOnlyActive` -/

/-- `tx = db.transaction(); store.put(1, 1).onsuccess = () => tx.commit(); tx.commit()` -/
def committingTwice : Prog where
  txs := [writer]
  reqs := [{ tx := 0, store := 0, op := .put 1 1, onSuccess := [.commit 0] }]
  main := [.openTx 0, .place 0, .commit 0]

theorem complete_twice (o : Opts) (h : o.cleanupOnlyActive = false) :
    ∃ w, Reachable committingTwice o oneStore w ∧ w.log = [.complete 0, .complete 0, .success 0 .ok] := by
  obtain ⟨a, b, c, d, e, f⟩ := o; cases h
  have : (run committingTwice ⟨a, false, c, d, e, f⟩ (init committingTwice oneStore) [0,0,0,0,0,0,0,0,0,0,0,0,1,0,0]).any
      (fun w => w.log = [.complete 0, .complete 0, .success 0 .ok]) = true := by
    cases a <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
  obtain ⟨w, h1, h2⟩ := run_any this
  exact ⟨w, .later .init h1, by simpa using h2⟩

theorem not_oneEnding_of_cleanup {o : Opts} (h : o.cleanupOnlyActive = false) : ¬ OneEnding o := fun hn => by
  obtain ⟨w, hr, hl⟩ := complete_twice o h
  have := hn _ _ w 0 hr
  rw [hl] at this; revert this; decide

/-- `tx = db.transaction(); tx.commit()`, and then the cleanup steps make it inactive. -/
def committing : Prog := { txs := [writer], reqs := [], main := [.openTx 0, .commit 0] }

theorem not_commitIsFinal {o : Opts} (h : o.cleanupOnlyActive = false) : ¬ CommitIsFinal o := fun hn => by
  obtain ⟨a, b, c, d, e, f⟩ := o; cases h
  have h1 : (run committing ⟨a, false, c, d, e, f⟩ (init committing oneStore) [0, 0]).any (fun w =>
      (w.tx 0).any (·.st = .committing) && (run committing ⟨a, false, c, d, e, f⟩ w [0]).any fun w' =>
        (w'.tx 0).any (·.st = .inactive)) = true := by
    cases a <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
  obtain ⟨w, l1, h2⟩ := run_any h1
  rw [Bool.and_eq_true] at h2
  obtain ⟨w', l2, h3⟩ := run_any h2.2
  obtain ⟨x, hx, hs⟩ := any_some h2.1
  obtain ⟨x', hx', hs'⟩ := any_some h3
  have := hn _ _ w w' 0 x x' (.later .init l1) hx (by simpa using hs) l2 hx'
  simp_all

/-- `tx = db.transaction(); store.put(1, 1); tx.abort()`. The cleanup steps make the aborted transaction inactive, and
then it waits forever for requests that no longer have events. -/
def abortedWithRequest : Prog where
  txs := [writer]
  reqs := [{ tx := 0, store := 0, op := .put 1 1 }]
  main := [.openTx 0, .place 0, .abort 0]

theorem stuck {p o} (is) (h : (run p o (init p oneStore) is).any (fun w =>
    (next p o w).isEmpty && w.txs.any (·.st ≠ .finished)) = true) : ¬ NothingStuck o := fun hn => by
  obtain ⟨w, l, h⟩ := run_any h
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, x, hx, h2⟩ := h
  exact h2 (hn _ _ w x (.later .init l) h1 hx)

theorem not_nothingStuck_of_cleanup {o : Opts} (h : o.cleanupOnlyActive = false) : ¬ NothingStuck o := by
  obtain ⟨a, b, c, d, e, f⟩ := o; cases h
  apply stuck (p := abortedWithRequest) (List.replicate 9 0)
  cases a <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- `a = db.transaction(); a.abort(); b = db.transaction()`. The cleanup steps bring `a` back after `b` may start. -/
def resurrected : Prog := { txs := [writer, writer], reqs := [], main := [.openTx 0, .abort 0, .openTx 1] }

theorem not_exclusive {o : Opts} (h : o.cleanupOnlyActive = false) : ¬ Exclusive o := fun hn => by
  obtain ⟨a, b, c, d, e, f⟩ := o; cases h
  have h1 : (run resurrected ⟨a, false, c, d, e, f⟩ (init resurrected oneStore) [0,0,0,1,0,0,0,0,0]).any (fun w =>
      (w.tx 0).any (fun x => x.started && x.st ≠ .finished) && (w.tx 1).any (fun x => x.started && x.st ≠ .finished)) = true := by
    cases a <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
  obtain ⟨w, l, h2⟩ := run_any h1
  rw [Bool.and_eq_true] at h2
  obtain ⟨x, hx, hs⟩ := any_some h2.1
  obtain ⟨y, hy, ht⟩ := any_some h2.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs ht
  have := hn _ _ w x y writer writer (.later .init l) (tx_mem hx) (tx_mem hy) (by simp [tx_id hx, tx_id hy])
    (by rw [tx_id hx]; rfl) (by rw [tx_id hy]; rfl) ⟨0, by simp [writer], by simp [writer]⟩ (.inl rfl) hs.1 ht.1
  exact this.elim hs.2 ht.2

/-- As `resurrected`, but `b` writes, and its success handler aborts `a` again:
`store_b.put(1, 1).onsuccess = () => a.abort()`. The model accepts that, because `a` is inactive again. -/
def abortingTwice : Prog where
  txs := [writer, writer]
  reqs := [{ tx := 1, store := 0, op := .put 1 1, onSuccess := [.abort 0] }]
  main := [.openTx 0, .abort 0, .openTx 1, .place 0]

/-- The path until `a.abort()` is about to run a second time. With `prose`, `a` has one more possible step, which shifts
the position of `b`'s. -/
def untilSecondAbort (prose : Bool) : List Nat := [0,0,0,0,1,0,0,0,0,0, if prose then 1 else 0, 0]

theorem not_onlyOwnWrites {o : Opts} (h : o.cleanupOnlyActive = false) (hu : o.undoLog = false) : ¬ OnlyOwnWrites o := fun hn => by
  obtain ⟨a, b, c, d, e, f⟩ := o; cases h; cases hu
  have h1 : (run abortingTwice ⟨a, false, c, d, e, false⟩ (init abortingTwice oneStore) (untilSecondAbort a)).any (fun w =>
      (w.tx 1).any (fun x => x.started && x.st ≠ .finished) &&
      (next abortingTwice ⟨a, false, c, d, e, false⟩ w).any fun w' => getStore w'.stores 0 ≠ getStore w.stores 0 && w'.tx 1 = w.tx 1) = true := by
    cases a <;> cases c <;> cases d <;> cases e <;> decide
  obtain ⟨w, l, h2⟩ := run_any h1
  rw [Bool.and_eq_true, List.any_eq_true] at h2
  obtain ⟨x, hx, hs⟩ := any_some h2.1
  obtain ⟨w', hw, h3⟩ := h2.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs h3
  refine hn _ _ w w' 1 x writer 0 ?_ (.later .init l) hx hs.1 hs.2 rfl rfl (by simp [writer]) hw h3.1 (h3.2.trans hx)
  intro r hr t ht
  simp only [abortingTwice, List.mem_singleton] at hr; subst hr
  cases ht; simp [writer]

/-- In the end `a` got two abort events, and `b` a complete event, although the value it wrote is gone.

The two abort events follow from the spec's text. The lost write follows only from how the model undoes changes, by
writing back a snapshot: the spec says "the changes made by the transaction are reverted", and `a` made none. The two
agree as long as `Exclusive` and `OnlyOwnWrites` hold, which is what the amendment buys. -/
theorem second_abort (o : Opts) (h : o.cleanupOnlyActive = false) (hu : o.undoLog = false) :
    ∃ w, Reachable abortingTwice o oneStore w ∧ next abortingTwice o w = [] ∧
      w.log = [.complete 1, .aborted 0 none, .success 0 .ok, .aborted 0 none] ∧ w.stores = [(0, [])] := by
  obtain ⟨a, b, c, d, e, f⟩ := o; cases h; cases hu
  have : (run abortingTwice ⟨a, false, c, d, e, false⟩ (init abortingTwice oneStore) (untilSecondAbort a ++ List.replicate 6 0)).any
      (fun w => (next abortingTwice ⟨a, false, c, d, e, false⟩ w).isEmpty &&
        w.log = [.complete 1, .aborted 0 none, .success 0 .ok, .aborted 0 none] && w.stores = [(0, [])]) = true := by
    cases a <;> cases c <;> cases d <;> cases e <;> decide
  obtain ⟨w, l, h⟩ := run_any this
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
  exact ⟨w, .later .init l, h.1.1, h.1.2, h.2⟩

/-! ## `failureDooms` -/

/-- `store.put(1, 1).onsuccess = () => tx.commit(); store.add(1, 2)`, where the `add` has already failed when `commit()`
is called, but its error event is still queued. -/
def failingBeforeCommit : Prog where
  txs := [writer]
  reqs := [{ tx := 0, store := 0, op := .put 1 1, onSuccess := [.commit 0] }, { tx := 0, store := 0, op := .add 1 2 }]
  main := [.openTx 0, .place 0, .place 1]

/-- The transaction completes, after an error event that nobody handled. -/
theorem complete_after_failure (o : Opts) (h : o.failureDooms = false) :
    ∃ w w' x q, Reachable failingBeforeCommit o oneStore w ∧ w.tx 0 = some x ∧ x.st = .committing ∧ q ∈ x.reqs ∧
      q.result = some (.err .constraint) ∧ Later failingBeforeCommit o w w' ∧
      w'.log = [.complete 0, .error 1 .constraint, .success 0 .ok] ∧ w'.stores = [(0, [(1, 1)])] := by
  obtain ⟨a, b, c, d, e, f⟩ := o; cases h
  have : (run failingBeforeCommit ⟨a, b, c, false, e, f⟩ (init failingBeforeCommit oneStore) [0,0,0,0,0,0,0,0,1,0]).any (fun w =>
      (w.tx 0).any (fun x => x.st = .committing && x.reqs.any (·.result = some (.err .constraint))) &&
      (run failingBeforeCommit ⟨a, b, c, false, e, f⟩ w [0,0,0,0,0,0,0]).any fun w' =>
        w'.log = [.complete 0, .error 1 .constraint, .success 0 .ok] ∧ w'.stores = [(0, [(1, 1)])]) = true := by
    cases a <;> cases b <;> cases c <;> cases e <;> cases f <;> decide
  obtain ⟨w, l, h⟩ := run_any this
  rw [Bool.and_eq_true] at h
  obtain ⟨x, hx, hs⟩ := any_some h.1
  obtain ⟨w', l', h'⟩ := run_any h.2
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hs h'
  obtain ⟨hs, q, hq, he⟩ := hs
  exact ⟨w, w', x, q, .later .init l, hx, hs, hq, he, l', h'.1, h'.2⟩

theorem not_failureAborts {o : Opts} (h : o.failureDooms = false) : ¬ FailureAborts o := fun hn => by
  obtain ⟨w, w', x, q, hr, hx, hs, hq, he, hl, hlog, -⟩ := complete_after_failure o h
  exact hn _ _ w w' 0 x q _ hr hx hs hq he hl (by simp [hlog])

/-! ## `prose` -/

/-- `db.transaction()` and nothing else: no numbered step of the spec ever commits it. -/
def empty : Prog := { txs := [writer], reqs := [], main := [.openTx 0] }

theorem not_nothingStuck_of_prose {o : Opts} (h : o.prose = false) : ¬ NothingStuck o := by
  obtain ⟨a, b, c, d, e, f⟩ := o; cases h
  apply stuck (p := empty) (List.replicate 4 0)
  cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-! ## The literal spec -/

theorem literal_not_oneEnding : ¬ OneEnding literal := not_oneEnding_of_throw rfl
theorem literal_not_oneEnding' : ¬ OneEnding literal := not_oneEnding_of_cleanup rfl
theorem literal_not_failureAborts : ¬ FailureAborts literal := not_failureAborts rfl
theorem literal_not_commitIsFinal : ¬ CommitIsFinal literal := not_commitIsFinal rfl
theorem literal_not_exclusive : ¬ Exclusive literal := not_exclusive rfl
theorem literal_not_nothingStuck : ¬ NothingStuck literal := not_nothingStuck_of_cleanup rfl
theorem literal_not_onlyOwnWrites : ¬ OnlyOwnWrites literal := not_onlyOwnWrites rfl rfl
theorem noProse_not_nothingStuck : ¬ NothingStuck { prose := false } := not_nothingStuck_of_prose rfl

#print axioms literal_not_oneEnding
#print axioms literal_not_oneEnding'
#print axioms literal_not_failureAborts
#print axioms literal_not_commitIsFinal
#print axioms literal_not_exclusive
#print axioms literal_not_nothingStuck
#print axioms literal_not_onlyOwnWrites
#print axioms noProse_not_nothingStuck
#print axioms second_abort
end Idb.Tx.Counterexamples
