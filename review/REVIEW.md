# AI review of "Proving IndexedDB"

> Written by Claude, not by a person.

21 December 2026. A review of the report (`report/index.html`, also published as a Claude artifact) and of the repository at
commit `622f081`, before the report is read for its findings. Nothing in the project was changed for this review.

Severity: **critical** would mean that a headline conclusion is wrong; **high**, that a conclusion needs changing before
anyone relies on it; **medium**, that a claim needs a correction or a caveat; **low**, wording.

## Verdict

Nothing critical. The three headline browser bugs (Firefox `commit()` after a failure, Firefox `advance(n)` on unique cursors,
WebKit index cursors that go back) are real, reproduce, and still look new. Four problems are high: one spec finding
presented as new was discussed in 2018, the "corrected spec" is partly fitted to browser behaviour, the proofs don't cover
the engine that passes WPT, and the chart behind "`commit()` is the trouble spot" compares unequal injection rates.

## What was checked

- A clean `lake build` in a copy of `lean/` (35 s), then `lake build Idb.DataProofs`. Axiom lists read.
- The transaction, cursor, store, key generator, key conversion and connection-queue algorithms of `index.bs`
  (30 Oct 2026) compared line by line with `Tx.lean`, `Data.lean` and `Connections.lean`.
- `upstream/repros.mjs` (private and on-disk profiles), `upstream/wpt/run.mjs`, `finished-cursor.mjs`, `empty.mjs`,
  `revived.mjs`; the WPT run on the Lean engine; the transaction fuzzer at the report's settings and at matched rates.
- The existing results in `differential/results/`, reclassified (`review/classify.mjs`).
- Engine source in `/opt/src/engines` for the causes given for the WebKit and Firefox bugs.
- New tracker searches: Bugzilla and WebKit Bugzilla through their REST APIs, GitHub (w3c/IndexedDB, web-platform-tests/wpt,
  WebKit/WebKit, Dexie, idb), the local w3c/IndexedDB dump with wider patterns, and web searches for prior work.

## High

### 1. A spec finding presented as new was discussed in 2018

The report lists "A failure just before `commit()` is missed" (S3 in `upstream/FINDINGS.md`) as **not found**. It is in the
thread of [w3c/IndexedDB PR #242](https://github.com/w3c/IndexedDB/pull/242), the PR that added `commit()`. On 12 Dec 2018
([comment](https://github.com/w3c/IndexedDB/pull/242#issuecomment-446421869)) Chrome's engineers and the spec editor agreed
that a transaction may commit only if, when the backend receives `commit()`, every error has already been handled in `onerror`
on the page; otherwise it aborts. Chromium implemented that ([WPT PR 14761](https://github.com/web-platform-tests/wpt/pull/14761),
crbug 911877: "there may yet be unhandled errors that the browser has sent but the renderer has not yet seen").

The comment is in `/opt/src/trackers/comments.json`, which `FINDINGS.md` says was searched in full, so the searches missed it.
That breaks the rule in `GOALS.md` that nothing already known is presented as new.

The finding is still worth reporting, reframed: the model rediscovered a design decision that was agreed but never written into
the normative algorithm. The agreement also supports the `failureDooms` amendment, and the spec's behaviour for "`commit()` in
`onerror`", which is what WebKit departs from (B5).

### 2. The "corrected spec" is partly fitted to the browsers, which hides a finding

`failureDooms` (`lean/Idb/Tx.lean`) does more than make `commit()` notice failures whose event hasn't fired. It also replaces the
spec's rule that a request failing while the transaction is committing aborts it at once, giving every later request an
`AbortError`: in the amended model every remaining event still fires with its real result, and the transaction aborts afterwards.
The comment on the option says that all three browsers follow this rule "in outline". So the browsers' agreement with the
amended model is weaker evidence than it looks: in part the model was made to agree with them.

It also hides S4 of `FINDINGS.md`, a case where **all three browsers depart from the spec's text in the same way**. The report's own
headline Firefox program, `put(a); add(duplicate); put(b); commit()`, gives (from `lean/.lake/build/bin/oracle`):

```
literal   r0=ok r1~ConstraintError r2~AbortError T0:abort:ConstraintError
amended   r0=ok r1~ConstraintError r2=ok         T0:abort:ConstraintError
Chromium  r0=ok r1~ConstraintError r2=ok         T0:abort:ConstraintError
```

S4 is in neither the report's spec section nor its "What to file" table. The table "Does the browser follow the spec?" is in fact
"…the amended spec". Measured against the literal spec, programs with `commit()` differ much more often
(`differential/results/commit-5000-w0.json`, 2,000 programs):

| Programs that differ, with `commit()` | Chromium | Firefox | WebKit |
|---|---|---|---|
| from the literal spec | 248 | 177 | 310 |
| from the amended spec (as in the report) | 72 | 149 | 203 |

The report should show both, and say which amendments came from browser behaviour rather than from the text.

### 3. The proofs don't cover the engine that passes WPT

- WPT runs on `lean/Engine.lean` (715 lines) and `lean/Idb/Connections.lean` (313 lines), with no proofs. They reuse `Tx.abortTx`,
  `commitTx`, `land`, `runTask`, `runStep`, `canStart` and `Data.run`. But `Engine.processed` reimplements `Tx.execute` ("This is
  `Tx.execute` with the operation taken out"), `txStep` is its own deterministic scheduler, and rollback restores whole `Database`
  snapshots. The transaction theorems are about the worlds reachable through `Tx.next`, and nothing shows that the engine's steps
  are among them.
- The two proved models are disjoint. `Tx.lean` has number-to-number stores with put/add/get/delete, and no indexes, cursors or
  key generators. `Data.lean` is one transaction with no abort. So "indexes always match their stores", "the key generator never
  decreases" and "aborting restores the data" are never proved together. Nothing proves, for example, that indexes or generators
  are restored after an abort.
- `node/wpt-readings.json`: with `throwTerminates` or `failureDooms` set back to the letter, **no WPT result changes** on the default
  schedule (one test changes for `failureDooms` with `eager`). So WPT barely checks two of the transaction amendments. The report's
  "Comparing with browsers and WPT is what checks the reading" holds for the browsers, which is where item 2 applies.

The report says opening and upgrades aren't proved, but not the rest. "We connected the Lean model to Node" reads as if the proved
code is what WPT runs.

### 4. The chart behind "`commit()` really is the trouble spot" isn't a fair comparison

`differential/programs.mjs` inserts `commit()` into a script with probability 0.35, but `abort()` and `throw` with 0.08. Rerun
with the probability made a parameter (2,000 programs each, seed 5000; programs that differ only in the order of events from two
transactions left out, as in the report):

| Programs that differ from the amended model | Chromium | Firefox | WebKit |
|---|---|---|---|
| `commit()` at 0.35 (the report) | 72 | 149 | 203 |
| `abort()` at 0.08 (the report) | 35 | 17 | 4 |
| `commit()` at 0.08 | 15 | 42 | 60 |
| `abort()` at 0.35 | 125 | 113 | 65 |

Two of the counted kinds aren't what the chart suggests (`review/classify.mjs`):

- **14 of the `abort()` differences in both Chromium and Firefox** (51 each at 0.35) are S5: an idle transaction blocked by
  another one, where `abort()` throws because the browser has already started committing. `FINDINGS.md` says the text allows that.
  The model requires a transaction to have started before the prose rule commits it, so it is stricter than the spec here.
  These are false positives.
- **251 of the 424 `commit()` differences change only `tx.error`**, including all 72 of Chromium's, and 133 of WebKit's 203.

With S5 removed, Chromium differs about as often with `abort()` as with `commit()` (21 against 15 at 0.08, 74 against 72 at 0.35),
and every difference is `tx.error`. For Firefox and WebKit the claim survives clearly (42 and 60 against 3 and 4 at 0.08). The
"other" differences with `abort()` at 0.35 (10, 62, 64) weren't examined.

Rerun with: in `programs.mjs`, replace the two constants with `typeof features.commit === "number" ? features.commit : 0.35` (and
the same for `abort`), then `node fuzz.mjs 5000 2000 commit=0.08`. Run at most two browser sets at a time: five at once crashed
the browsers on this machine.

## Medium

### 5. `lake build` doesn't check every proof

`Idb.lean` doesn't import `Idb.DataProofs`, so the default build skips every data and cursor theorem: key order, index
consistency, cursors, `advance`, failures and generators. They do pass, with only the three standard axioms
(`lake build Idb.DataProofs`, 4 s). The README and the report both say `lake build` checks "every proof".

### 6. The WebKit bug is described too broadly

`review/webkit-trigger.mjs`, WebKit 27.2, index records 1/1 1/2 2/3 3/4 4/5:

| Change during the walk | WebKit |
|---|---|
| `update()` at the first record | 1/1 1/2 2/3 **1/2** 3/4 **1/2** 4/5 **1/2** |
| `delete()`, or an unrelated `put()`, at the first record | same repeats |
| `update()` at **every** record | correct |
| `update()` at the second record only | correct |
| `update()` at the first record, all index keys unique | correct |

It needs a change while unvisited records with the **same index key** remain. The report says "an old record comes back between
all the later ones" without that condition, and `FINDINGS.md` says "in every direction", although its own `prevunique` draft test
passes in WebKit. The narrower trigger probably explains why WPT misses it: `idbcursor-iterating-update.htm`, added for WebKit
178995, updates every record.

### 7. Two open WebKit bugs in the same area aren't cited

[178995](https://bugs.webkit.org/show_bug.cgi?id=178995) ("cursors fail to iterate on non-unique indexes with updates", 2017) and
[192987](https://bugs.webkit.org/show_bug.cgi?id=192987) ("cursor.update breaks cursor.continue functionality for indexes", 2018) are
both still NEW. They report records **skipped**, not repeated, and both repro programs now give the right answer in WebKit 27.2. So
B2 still looks new, but a WebKit triager will ask: cite both, and say that the fix for 190917 (same radar as 178995) added the
statement that causes B2.

### 8. The Firefox bug's evidence and draft test need tightening

- "The spec says the transaction 'will abort if a pending request fails'" quotes a `domintro note`, which is non-normative. The
  normative algorithm also gives abort for the headline program, in every schedule of the literal and the #489-only model, so cite
  the algorithm instead.
- Draft test 2 (`commit()` in a success handler, after the failing `add()`) is different. The literal spec allows both endings
  (`r1~ConstraintError T0:complete` is reachable), because this is S3. That test depends on the spec change in item 1, and should be
  filed with it, not as a plain Firefox bug.
- The cause given for Firefox is right: `ActorsParent.cpp` compares `mLastFailedRequest` with `mLastRequestBeforeCommit` for
  equality. So is the cause given for WebKit (`m_preIndexStatement` stepped again after `SQLITE_DONE`).

### 9. The closest prior work is missing

[Brucker and Herzberg, "Formalizing (Web) Standards: An Application of Test and Proof"](https://eprints.whiterose.ac.uk/133988/)
(TAP 2018), with "A formal semantics of the core DOM in Isabelle/HOL" (WWW 2018). They formalised the DOM standard in Isabelle/HOL,
checked their model against the relevant tests of WPT's `dom/` directory, and report that proof turned up properties the tests
don't cover. That is close to this project's question and method, and the report's "Is this noteworthy?" paragraph should compare
with it. Also related, though not a model of IndexedDB itself: a TanStack DB
[TLA+ refinement of its IndexedDB adapter](https://tanstack.com/db/latest/docs/contributing/oracle-reviews/2026-10-06-indexeddb-tla-refinement),
run in all three browsers, which found a fakeIndexedDB bug.

### 10. What proof added is overstated in two places

- "A finding testing could not see" (B7, finished cursors): the random tests missed it only because the harness drops a cursor once
  it is finished. A test that reads `cursor.key` after the end sees it at once, and the same Chromium bug was reported in 2011.
  Better: stating the theorem made us look at a state the harness ignored.
- "Which fixes are needed": the `_iff` theorems in `Needs.lean` prove necessity with small concrete counterexamples checked by
  `decide`, which a bounded model checker could also find. What only proof gives is sufficiency: with the fixes, the rule holds for
  every program. The report should say that, since it is its strongest argument for proof.

### 11. "Our four changes to the spec" undercounts the departures from the text

Besides the four transaction options, the models depart from the text in `getAll` for `prev` (#516) and the unique directions (#480),
where a finished cursor's position ends up (which is why `advance_eq_continues` is proved of the model, and `text_advance_differs` of
the text), and in `Connections.lean`: `serial`, `dropNew`, `committedOnly`, `abortFails`, the `fired` rule for upgrades, and
`positionalCount`. `GOALS.md` asks for every departure to be named. They are named in the code, but the report counts four.

## Low

- The table's first row, "If a request fails, `commit()` saves nothing", seems to contradict row 4, where `commit()` in `onerror`
  completes after a failure. Row 1 means failures not yet handled by script.
- "The first six rows gave the same result in 10 of 10 runs, the last in 3 of 3": `finished-cursor.mjs` runs once per browser.
- The `abort()` bar shows 0 for WebKit, but the data has 3 programs classified as differing. They look like order-only
  differences that `report.mjs` fails to recognise (two requests of different transactions interleaved), so the number is
  defensible, but the note doesn't say that they were reclassified by hand.

## What held up

- Every proof compiles from a clean build. There is no `sorry`, `native_decide` or added axiom, only `propext`, `Classical.choice` and
  `Quot.sound`. The two facts about doubles are hypotheses of their theorem, as stated.
- The transcription is careful where checked: cleanup, commit, abort, asynchronous execution, the success and error events,
  scheduling, iterating a cursor, storing a record, key generators and key conversion all match the text, apart from the departures
  named in the code. The literal counterexamples are real paths of the literal model.
- The six repros gave the reported result in 10 of 10 runs in private and on-disk profiles. The draft WPT tests fail only where the
  report says. `revived.mjs` and `empty.mjs` match `FINDINGS.md`.
- WPT on the Lean engine gives 1,543 passed and 17 failed again.
- The fuzzer runs and the data results reproduce the report's numbers exactly. Chromium differs in no data program, and every Firefox
  and WebKit data difference is a cursor step (`c1`, `c2`, `k1` and the `data-*.json` files in `differential/results/`).
- No earlier report of B1, B2 or B3 was found in these extra searches: Bugzilla quicksearch for `advance`, `nextunique`,
  `explicit commit` and `mLastFailedRequest` in IndexedDB; WebKit for cursor duplicates, updates, infinite loops and
  `SQLiteIDBCursor`; GitHub issues in wpt, WebKit, Dexie and idb; web searches. Chromium's tracker wasn't searched again and is
  still the weakest. The w3c tracker dump has 501 of #1–#522: 21 numbers are missing, and #520–#522 are newer than it. #522 is
  unrelated, and #520 is about splitting operations into parallel and event-loop steps, so neither duplicates a finding.

## Suggested order of fixes

1. Reclassify S3 as known (#242), and rewrite it as "agreed in 2018, never put into the algorithm".
2. Report against the literal spec as well as the amended one; add S4; say which amendments came from browsers.
3. Say plainly what the proofs cover: two separate models, and an unproved engine for WPT.
4. Redo the `commit()` chart at matched rates, without S5, and with `tx.error` shown separately.
5. Import `Idb.DataProofs` in `Idb.lean`.
6. Narrow the WebKit description, and cite 178995 and 192987 in the draft report.

## Files

- `review/classify.mjs`: splits fuzzer differences into `tx.error`, S5 and other.
  `node classify.mjs ../differential/results/abort-5000-w0.json`
- `review/webkit-trigger.mjs`: the trigger table in item 6, in all three browsers. `node webkit-trigger.mjs`
