# Verified IndexedDB in Rattle: feasibility

> Written before the main work. Partly out of date: the fix for the commit race proposed here is wrong. See `../upstream/FINDINGS.md`.

> Superseded in part by [DIRECTION.md](DIRECTION.md): Lean instead of Rattle, browser results, and a corrected fix for finding 4.

Researched 20 Dec 2026 against Rattle `3237c1496`, w3c/IndexedDB (30 Oct 2026) and WPT (20 Dec 2026).

## Verdict

Viable, with a narrower claim than "a formal proof of the IndexedDB spec". What is achievable:

> A machine-readable IndexedDB spec (with every deviation from the prose named), theorems about that spec,
> and an engine process proved to follow it. A thin, unverified JS binding on Node, tested with WPT.

Whether the formal spec matches the English one can't be proved, only reviewed and tested. That is where
WPT earns its place, and where the interesting findings will be.

The Rattle compiler bootstraps on this machine (16 threads, 30 GiB RAM) in 2 h 38 min, and its last two
stages match byte for byte. It then proved and ran Rattle's own `cat` example in 4 min 21 s, including the
first-time checking of the standard library. Not yet shown: that a Rattle program (as opposed to AnTT
definitions) can be proved against this spec. No Rattle code has been written yet.

## What the spike found

`antt-spike/` is about 290 lines of AnTT and checks in about a second with `--no-cache`.
`explorer/explore.mjs` tries every interleaving of one transaction, following the spec's steps literally.

| # | Finding | Evidence | Known? |
|---|---|---|---|
| 1 | `getAll*` on an index with `nextunique` reads past the end of its list for every non-empty range (no `count`) | Proved: `GetAll.literal-always-fails` | #480 |
| 2 | `commit()` in the task that created the transaction is undone by the cleanup steps, so a later `put` in a success handler is accepted. WPT requires it to throw | Explorer, scenario E | #489 |
| 3 | For the same reason, `preventDefault()` rescues a transaction after `commit()`. The spec's own description of `commit()` says that it can't | Explorer, scenario B | Consequence of #489; not mentioned there |
| 4 | In an already started transaction, `add(duplicate); tx.commit()` may either abort or complete, depending on whether the engine fails the `add` before or after `commit()` runs. Fixing #489 doesn't help. The spec's description says that it aborts | Explorer, scenario F; both runs proved possible in a small model, `Commit.antt` | No issue found in a few tracker searches. Needs an editor's opinion |
| 5 | An empty transaction finishes only because of a prose "must", which no numbered step performs | Explorer, scenarios C and D | Noted in #489's comments |
| 6 | `getAll*` with `prev` gives the last `count` records in ascending order. WPT wants them descending | Read, not modelled | #516 |

Also proved: "compare two keys" is reflexive, and swapping its arguments swaps its answer. In that file,
numbers are naturals, not doubles. Transitivity isn't proved yet, and is what sorted storage needs.

The fix for 4 first given here was wrong; see [DIRECTION.md](DIRECTION.md).

## Architecture

```
JS on Node (unverified, thin)            Rattle process (verified)
WebIDL objects, DOM events,      <---->  all states, exceptions and their order, scheduling,
structured clone, key conversion  pipes  keys, indexes, cursors, key generators, rollback
```

- **It has to be a separate process.** Rattle says that a program foreign code calls into needs
  `proved = False`, so a Node addon would lose the guarantee.
- **That costs little.** A blocking round trip from Node to another process over FIFOs took 6 us at p50 and
  under 10 us at p99 (`transport/bench.mjs`, against `cat`). So synchronous checks, such as whether to throw
  `TransactionInactiveError`, can run in the engine too, instead of in unverified JS.
- **The theorem** has the shape of Rattle's `cat` and zlib examples: at every moment, the bytes written are
  what the spec allows for the bytes read so far.
- **What helps:** std's `BTreeMap` has functional contracts, including `range`. Contracts on system calls exist.
- **fakeIndexedDB is the natural binding and test harness.** It has 5,413 lines of TypeScript and a WPT runner for
  Node. Its suite ran here in 50 s: 1,396 passed, 149 expected failures, 4 timeouts, 11 unstable.

## Handling bugs in the spec

A verified build can't contain a proof hole, but there are three honest options:

1. **Amend:** define `literal` and `amended`, prove `literal` wrong, and prove the engine against `amended`.
2. **Permit both:** state the spec as a relation that allows either outcome. This suits 4.
3. **Leave out:** weaken the contract to say nothing about that case.

Each amendment gets an entry with its issue number, the browsers' behaviour and the WPT test.

## Limits

- **JS semantics stay outside the proof:** getters, structured clone, key path evaluation on JS values, event
  dispatch and microtasks. The model takes them as inputs. The fakeIndexedDB failures that I looked at
  were mostly about WebIDL shape and event timing, which the unverified side decides.
- **Durability:** Rattle's contracts cover system calls, not what reaches the disk. Start in memory.
- **Liveness:** "every transaction finishes" can be proved of the abstract spec under fairness, but not of the
  running process, since total Rattle code can't do IO.
- **Out of scope on Node:** iframes, opaque origins, back/forward cache, workers and storage partitioning.
  fakeIndexedDB skips 19 such files.
- **AnTT rough edges met here:** no nested recursion, so an array key needs its own list type, and
  structural recursion only.

## Risks

| Risk | Response |
|---|---|
| Rattle and AnTT are days old in public, unmaintained, and have known soundness holes | Pin the commit. Claim "checked by AnTT", not "certain". Keep the spec small enough to port to Lean |
| The formal spec is wrong but the proofs pass | Keep the prose's step numbers beside each definition. Run the spec itself against WPT traces. Break it on purpose and check that something fails |
| Agents weaken contracts to make proofs pass | Spec changes need your review. Agents may freely edit only `src/` and `proofs/` |
| The proof effort is unknown | Lines of proof per line of code in Rattle's examples: 2.4 for zlib, 4.2 for the small compiler, 12 for the queue. Measure on milestone 2 before buying tokens for the rest |

## Milestones

1. **Spec only, in AnTT:** keys, ranges, stores, indexes, cursors, then the transaction state machine. Prove key order is
   total, records stay sorted, indexes agree with stores, aborts restore the state, and read/write
   transactions are isolated. This gives the spec findings even if everything after it fails.
2. **Go/no-go slice:** a Rattle engine for `open`, `put`, `get` and `commit` in one store, proved, with Node talking to it.
   Record tokens and hours.
3. **All data operations:** indexes, cursors, `getAll*` and key generators.
4. **Concurrency:** many connections, upgrades, blocking and scheduling. The hardest proofs.
5. **Report upstream:** issues, WPT tests for the gaps, and maybe files on disk.

Prior work: [w3c/IndexedDB#484](https://github.com/w3c/IndexedDB/pull/484), an open pull request from someone working on Servo, models
connections and transactions in TLA+. It counts requests but not their failures, so it can't show 4.
