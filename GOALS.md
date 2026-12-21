# Goals

Agreed 21 Dec 2026, before the main work started. Background: `research/DIRECTION.md`, `research/FEASIBILITY.md`.

**Question:** does it make sense to "prove" a browser spec, and does it teach us anything? IndexedDB is the test subject.

## Finished means

1. A Lean 4 model of IndexedDB that runs, with theorems about it. Every deviation from the spec's text is named.
2. The model compared with Chromium, Firefox and WebKit on generated programs, and with WPT.
3. A list of spec and browser bugs, each with a reproduction.
4. **Every finding searched for** in the w3c/IndexedDB, Bugzilla, WebKit and Chromium trackers. Required, not optional:
   nothing already known is presented as new, and the searches are recorded, including where they fell short.
5. A Claude artifact: what we learned and how we know it.

## Questions the report has to answer

- **Did proof add anything** over a model in C, Rust or JavaScript? Each finding records what found it: reading, modelling,
  exhaustive search, browser comparison, WPT or proof. If proof found nothing, say so.
- **Is `commit()` unusually buggy**, or just where we looked first? Compare rates of disagreement for generated programs
  with and without it.

## Rules

- Node owns JS semantics (event loop, microtasks, event dispatch, structured clone). The model takes them as inputs.
- No `sorry` and no added axioms in anything reported as proved. State what each theorem leaves out.
- Known spec bugs: keep the literal version, name the amendment, move on.
- Bugs are drafted for review. Nothing is filed upstream without the owner's approval.
- Commit each finished step.
