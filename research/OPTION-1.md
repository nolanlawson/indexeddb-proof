# Joining the two proved models: written before starting

21 December 2026. The question is whether proving the *spec* teaches us anything. Browsers aren't the subject here.

**Theorem wanted.** In every reachable world, for every program, with real stores (records, indexes, key generators):
1. every index matches its store, also after aborts;
2. the data equals the committed transactions applied one after another, and aborted ones leave nothing behind;
3. a transaction with a failed request that the page didn't handle never commits.

1 to 3 together are "all or nothing". 2 alone is not: it accepts a transaction that commits despite a failure.

**So that it isn't trivial:** "abort" must be modelled as the text has it, undoing the changes *made by that transaction*, not as
putting back a saved copy. That the two are the same is then something to prove, and should need transactions not to overlap.

**Predictions**
- All three hold for the corrected spec. 2 and 3 fail for the text as written (2 because of #489 and of throwing success handlers).
- Most likely we learn no new spec bug. If so, the report will say so.
- Most likely place for a surprise: key generators, and what the text says about undoing them.

**Counts as learning something:** a rule the text needs but doesn't state; a theorem that is false of the corrected spec; a fifth
necessary fix; or a place where the text doesn't say what happens. "It is proved now" alone doesn't count.
