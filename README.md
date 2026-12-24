# Does it make sense to prove a browser spec?

An experiment on IndexedDB: a model of the W3C spec in Lean 4, theorems about it, and comparisons with Chromium, Firefox, WebKit and WPT.

The code, proofs and documents here were written by Claude, directed by Nolan Lawson, who checked and filed the browser bugs by hand. No person has reviewed the Lean.

- `upstream/FINDINGS.md`: the bugs found, how, and whether they were already known. `upstream/TRACKER.md`: what is filed and what is left.
- `lean/Idb/Tx.lean`, `Data.lean`, `Connections.lean`: the model. `Statements.lean`, `Proofs/`, `DataProofs/`: the theorems.
- `differential/`: random programs, compared with real browsers.
- `node/`: an IndexedDB for Node that runs on the Lean model, and a WPT runner.
- `GOALS.md`: what was agreed beforehand. `research/`: earlier notes; the fix for the commit race proposed there turned out to be wrong.

```
. ~/.elan/env && cd lean && lake build            # check the model and every proof
cd upstream && node repros.mjs && node wpt/run.mjs  # each browser bug
cd differential && node fuzz.mjs 5000 2000 commit && node data.mjs 20000 4000 cursor
cd node && ./build.sh && node wpt/run.mjs           # WPT on the Lean engine
```
The browsers are Playwright builds in `/opt/src/browsers` (`PLAYWRIGHT_DIR`), and WPT is in `/opt/src/wpt`.
