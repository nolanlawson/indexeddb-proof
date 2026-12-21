# Option 1: results

21 December 2026. This file reports on `research/OPTION-1.md`, which is unchanged. Branch `worktree-agent-ad13f03da37b60889`.
To check everything: `cd lean && lake build` (Lean 4.37.1, core only). No `sorry`, `axiom` or `native_decide`. Every
theorem named below depends only on `propext`, `Classical.choice` and `Quot.sound` (`#print axioms` in the build output).

## What the text says (`/opt/src/IndexedDB/index.bs`)

Abort, in the prose (≈1046–1056):
> A transaction can be aborted at any time before it is finished, even if the transaction isn't currently active or hasn't
> yet started. … An abort will also be initiated following a failed request that is not handled by script.
> When a transaction is aborted the implementation must undo (roll back) any changes that were made to the database during
> that transaction.

In the "abort a transaction" algorithm (≈5243):
> All the changes made to the database by the transaction are reverted.

Key generators (≈1547–1560):
> Modifying a key generator's current number is considered part of a database operation. This means that if the operation
> fails and the operation is reverted, the current number is reverted to the value it had before the operation started. …
> Likewise, if a transaction is aborted, the current number of the key generator for each object store in the transaction's
> scope is reverted to the value it had before the transaction was started.

In "fire an error event" (≈5575–5598), the abort happens only for an active transaction:
> If transaction's state is active, then: … If event's canceled flag is false, then run abort a transaction …

Both readings of abort are in the text. The algorithm says "undo the transaction's changes". The key-generator paragraph says
"put back the value from before it started". The model has both (`Opts.undoLog`), and the second is a theorem about the first.

## The model, and why it has this shape

`Tx` is now generic over the stores (the `Backend` class in `lean/Idb/Tx.lean`): a store type, operations, `perform`, and a
change record (`diff`/`revert`). There are two instances:
- `small`: the numbers-only stores. All the earlier theorems use it, unchanged in meaning.
- `Joined.tables ext` (`lean/Idb/Joined.lean`): the real stores of `Data.lean`, with sorted records, unique and multiEntry
  indexes, and key generators. A change records each record's old value, its old index entries and the generator's old number.

I chose the generic form, not a separate model plus a projection, because the earlier proofs, the oracles and `Engine` all
still build with it.

Checks:
- The old oracle on 4000 random programs gives the same output as master's binary.
- Node runs WPT with the same per-test results as master: 1543 passed, 17 failed, 0 differences test by test.
- `lake build Engine` succeeds. `dataOracle` is unchanged, since `Data.lean` was not touched.
- The joined model and the small one agree on random programs (`differential/joined.mjs`).

Cursors are left out: a cursor's request is placed again at each step, which the program language cannot say.

Abort, in the model:
- with `undoLog`: undo the journal of this transaction's own changes, newest first;
- without it: put back the copy taken at start (`before`).

A ghost record of what each transaction ran (`ran`) and of whether it was aborted (`dead`) is used only by the proofs.

## Results

### Part 2: the data is the completed transactions, run one after another in creation order

Proved for any stores that obey `Laws Ok` (`lean/Idb/JoinedProofs/Part2End.lean`, `addsUp_of`), under three conditions:
- `throwTerminates` holds;
- aborts either undo the log, or put back a copy with #489's rule (`cleanupOnlyActive`);
- with the undo log, the initial stores satisfy `Ok`.

The conclusion, once every transaction has finished:
- every store equals the serial replay of the completed transactions' requests;
- every success or error event of those requests reported exactly the replay's result.

Instantiated for the small stores (`SmallLaws.lean`):
- `corrected_addsUp : AddsUp corrected`, exactly as stated in `JoinedStatements.lean`;
- `addsUp_snapshot`, for any options with throwTerminates ∧ coA ∧ ¬undoLog;
- `addsUp_undo`, for undoLog ∧ throwTerminates, with initial stores sorted.

The proof rests on one invariant, `DInv` in `Part2.lean`, with three parts:
- the stores equal the replay of everything that has run (in creation order, aborted ones excluded), and so do the results;
- every live transaction's undo gives the replay without that transaction;
- exclusivity: of two transactions that can both still be undone, the later one in creation order touches only stores the
  earlier one cannot write.

**Serial order.** Creation order is right, for read-only transactions too. The results of reads are part of the statement,
and they hold in creation order because a read-only transaction cannot start while an earlier, overlapping read-write one
is unfinished (`canStart`). No other order was needed.

Refuted, with checked counterexamples on the small stores (`JoinedProofs/Counterexamples.lean`, found by BFS, checked by
`decide`; each holds for every value of the other options):
- `not_addsUp_of_throw`: without throwTerminates, whichever way aborts are undone. A throwing success handler leaves the
  write in place.
- `not_addsUp_of_snapshot`: without #489 when aborts put back a copy. A second abort puts the copy back over another
  transaction's committed write. **With the undo log, #489 is not needed for part 2** (`addsUp_undo` has no coA).
- `literal_not_addsUp`.
- `not_addsUp_unsorted` (`SmallLaws.lean`): with the undo log, an unsorted initial store does not come back.

**Hypotheses that turned out necessary:**
- `Laws`, about the stores: an empty store is fine; `perform` keeps stores fine; a read changes nothing; undoing a recorded
  change just after it was made gives the old store.
- With the undo log, well-formed initial stores (`not_addsUp_unsorted` shows this is needed). This is a limit of the model's
  stores, not of the spec: `revert` re-inserts in key order.
- `p.Scoped`: a request uses only a store in its transaction's scope. The spec enforces this with an exception.
- Snapshot restore needs no well-formedness at all.

### Part 3: a failed request that nobody handled means no commit

The text reads two ways here, and nothing below settles it. Under the reading of the lifetime prose, the 2018 agreement in
#242 and WebKit, `commit()` in `onerror` does not cancel the abort (`eventDooms`). Under the reading of the algorithm, Chromium
and Firefox, it does, because the abort happens only if the transaction is still active when the dispatch ends.

- **Prose reading** (`Part3.lean`): `unhandledAborts (eventDooms) (failureDooms) : UnhandledAborts o`, and
  `corrected_unhandledAborts`. If an error event's dispatch ends with no `preventDefault()`, the transaction never completes.
  - Both options are needed: `not_unhandledAborts_of_event` and `not_unhandledAborts_of_failure` refute it without either,
    and `literal_not_unhandledAborts` / `amended_not_unhandledAborts` refute it for those option sets.
- **Algorithm reading**: `unhandledAborts_active`, for **any** options. If the dispatch ends with no `preventDefault()` and
  the transaction still active (it started), the transaction never completes.
  - This is weaker in a way that matters. The hypothesis "still active" leaves out both ways around the abort:
    - `commit()` in the handler;
    - #242's case, `commit()` before the error event fires (`failingBeforeCommit`).
  - So under this reading, OPTION-1's part 3 as written ("a transaction with a failed request that the page didn't handle
    never commits") holds only if `commit()` counts as handling. Without failureDooms, it fails even then.

### Part 1: indexes match their stores, also after aborts

**Not proved.** I ran out of time for the `Laws` instance of `Joined.tables`: well-formedness with distinct multiEntry keys,
and revert∘diff on sorted records.
- What is there: random testing, about 13,500 programs over the option sets, with 0 failures, the literal options included.
- `run_wellFormed` (`DataProofs/WellFormed.lean`) already covers a single operation.
- What is missing:
  - `Laws (Joined.tables ext)`;
  - `WellFormed` kept by `revert`.

  With those, part 1 follows from `DInv.same` plus `replay_ok` in undo mode, and from a simple invariant in snapshot mode.
- Part 2 for the real stores is missing for the same reason: it is that same `Laws` instance applied to `addsUp_of`.

### Undo versus restoring a copy (`SameUndo`)

- Refuted without coA: `not_sameUndo`, by exhaustive exploration (`decide +kernel`).
- **Not proved** with coA. What is proved is weaker: in both modes, under exclusivity, each abort of a live transaction gives
  the same stores as the replay without it (`DInv.own`). So the two kinds of abort land on the same data. The full
  reachability equivalence was not done.
- The prediction "should need transactions not to overlap" is right: exclusivity (`Excl`) is exactly what `own` uses.

## Predictions in OPTION-1.md

| Prediction | Verdict | Why |
|---|---|---|
| All three hold for the corrected spec | **Partly right; part 1 unproved** | Part 2 proved for `corrected` on small stores, part 3 proved; part 1 untested by proof (random tests pass). And "the corrected spec" needed a reading choice for part 3: it holds with `eventDooms`; under the other reading it holds only in the weaker form. |
| 2 and 3 fail for the text as written | **Right** | `literal_not_addsUp`, `literal_not_unhandledAborts`. |
| 2 fails because of #489 and throwing success handlers | **Half right** | Throwing handlers: yes, in both modes. #489: only when abort restores a copy; under the text's own "undo the changes", #489 is not needed for part 2. |
| Most likely no new spec bug | **Right, with a caveat** | Nothing new against the tracker. The `commit()`-in-`onerror` split was already in our earlier report (B5), and the tracker has #242 but no issue on it. |
| Most likely surprise: key generators | **Wrong** | No surprise found. On random programs over the real stores, undoing each generator change and putting back the number from the start never differed. This is tested, not proved, because part 1/2 on the real stores is missing. The only gap is that "the value it had before the transaction was started" is not defined for a transaction that never started, which changed nothing anyway. |

## Did we learn something, by OPTION-1.md's definition?

- **A rule the text needs but doesn't state.** Yes, two, both already known from earlier work rather than from this proof:
  throwTerminates, and failureDooms (#242). This option re-proved that both are necessary, now on the joined model.
- **A theorem false of the corrected spec.** No.
- **A fifth necessary fix.** Not as a fix but as a reading choice. Part 3 in the form OPTION-1 states it needs `eventDooms`.
  That is the prose's reading, not the algorithm's, and the browsers split 2–1. Which reading is right is for the user. The
  proof made exactly one thing precise: under the algorithm's reading, part 3 must be weakened to "still active when the
  dispatch ends" (`unhandledAborts_active`).
- **A place where the text doesn't say what happens.** Yes, small:
  - The two descriptions of abort ("revert the changes made by the transaction" and "the value it had before the
    transaction was started") are different operations. They agree only under exclusivity plus #489, or under the undo
    reading.
  - The interaction with #489 is new information: **which of the two readings you take decides whether #489 is needed for
    serializability.**
  - The key-generator sentence is undefined for never-started transactions (harmless).

Honest summary: one new piece of understanding came out of the proof itself. #489 matters for part 2 only under the
"restore a copy" reading, and the text uses both readings. The other items were known before this option, or are model
artifacts (sorted stores).

## Left out

- Part 1 proof.
- `Laws` for the real stores, and so parts 1–2 on real stores; part 2 is proved for the small stores.
- `SameUndo` under coA.
- Cursors.
- Schema changes and upgrade transactions.

## Size

New Lean: about 3,300 lines in `JoinedProofs/`, plus `Joined.lean`, `JoinedStatements.lean` and `JoinedOracle.lean` (about
3,670 with the two test scripts). Changes to `Tx.lean` and the earlier proofs: 408 lines added, 247 removed.
