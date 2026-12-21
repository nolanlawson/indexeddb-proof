# Direction after the first review

> Written before the main work. Partly out of date: the fix for the commit race proposed here is wrong. See `../upstream/FINDINGS.md`.

21 Dec 2026. Follows `FEASIBILITY.md`; where they differ, this file is newer.

**Goal:** find out whether proving things about a browser spec makes sense, and what it teaches.
The database is the test subject, not the product.

## Evidence that it teaches something

Modelling the spec turned up two cases that real browsers disagree on. Each cell is 60 of 60 runs
(`browsers/commit-race.mjs`; Playwright builds of Chromium 161, Firefox 162, WebKit 27.2).

| A transaction has a good write, then a failing `add(duplicate)` | Spec's algorithms | Chromium | Firefox | WebKit |
|---|---|---|---|---|
| F: success handler runs `add(duplicate); tx.commit()` | either, by timing | abort | **complete** | abort |
| H: `onerror` calls `tx.commit()` without `preventDefault()` | complete | complete | complete | **abort** |
| Control: `add(duplicate); tx.commit()` in the creating task (in WPT) | abort | abort | abort | abort |

- In F, Firefox keeps the first write although the second failed. The spec's description of `commit()` says that it aborts.
- No WPT test was found for F or H in the files that call `commit()`. No report was found in a few searches of
  the spec's tracker and Bugzilla. Neither search was exhaustive.
- A model and exhaustive search found these, not proof. What proof added: with the fix, NO schedule completes
  in F (`lean-spike/Commit.lean`, `fixed_never_completes`), in a small model of one transaction and one failing request.

**Correction.** The fix for F as first coded in the explorer (abort if the state is committing after the error event)
breaks a WPT test, scenario G. The corrected rule: abort if the transaction was already committing when the event
fired, or if its handlers called `commit()` without `preventDefault()`. The second half settles H as WebKit does,
and is a choice for the spec's editors.

## Lean instead of Rattle

| | Rattle/AnTT | Lean 4 |
|---|---|---|
| What is proved | The machine code | The Lean program; its compiler and runtime are trusted |
| Loading into Node | Separate process, or lose the guarantee; ~6 us | Ordinary addon, works here; 0.24 us |
| Setup here | 2 h 38 min bootstrap | 83 s download |
| Same findings ported | #480 and F | #480 and F, plus transitive key order and the fix for every schedule |
| Maturity | Unmaintained research preview | Maintained, widely used, large library |

Proving machine code doesn't serve the goal. A spec that people can read, run and prove things about does.
The latency figures are for different payloads, so only their rough size matters.

Also considered: TLA+/Quint (good at finding races, but no proofs about data or usable engine; w3c/IndexedDB#484 already does
part of it), Dafny/Verus (good for a fast engine later), Rocq/Isabelle (as capable, no advantage here).

## Design

1. **The Lean spec is executable** and is a relation: it gives every outcome the spec allows.
2. **The same Lean code, compiled, is the first engine.** There is no second implementation to prove.
3. **Node owns JS:** event loop, microtasks, event dispatch, structured clone, getters. It tells Lean "a request
   was made", "this callback has ended" and "commit was called"; Lean answers with an exception or events to fire.
4. **WPT checks the model.** fakeIndexedDB's runner is a shortcut for that; its implementation isn't reused.
5. **Real browsers are test subjects too.** Generate small programs, get the allowed outcomes from Lean, and report
   where browsers differ from it or from each other.

## Milestones, with places to stop

1. **Transactions** in Lean: many requests and transactions, errors, `commit()`, `abort()`. Compare with three browsers.
   *Stop if it finds nothing beyond F, H and the known issues.*
2. **Data:** keys (with doubles), stores, indexes, cursors, `getAll*`. Prove order, index consistency and rollback.
3. **Run WPT** through a thin Node binding.
4. **Upgrades, many connections, blocking.**
5. **Write up, and report upstream** with a WPT test for each finding.

A faster engine proved equal to the spec is optional, after all this.
