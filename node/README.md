# IndexedDB for Node, decided by Lean

The database is compiled Lean: transactions (`lean/Idb/Tx.lean`), data (`Data.lean`), connections, upgrades and deletion
(`Connections.lean`), joined by `lean/Engine.lean`. JS only converts values and dispatches events. It exists to run
web-platform-tests against the Lean model. It keeps everything in memory, works on one thread per process, and is slow with large stores,
because the model's stores are lists.

```sh
./build.sh                          # needs elan, gcc and Node's headers
node wpt/run.mjs                    # all of WPT's IndexedDB tests, about 8 s; writes wpt-results.json
node wpt/run.mjs idbcursor          # only files with that in their name; writes nothing
node wpt/run.mjs --engine=fake      # the same tests and harness on fakeIndexedDB; writes wpt-results-fake.json
node wpt/readings.mjs               # which tests notice each departure from the spec's text; writes wpt-readings.json
node probes.mjs                     # questions that WPT doesn't settle, here and in three browsers
node bench.mjs                      # rough speed
```

| | |
|---|---|
| `addon.cc` | loads the Lean code; one call takes and gives bytes. Also drains microtasks between listeners, which Node doesn't |
| `lib/engine.mjs` | those bytes; JS values to and from keys; key paths |
| `lib/events.mjs` | DOM events: Node's own have no bubbling and hide exceptions |
| `lib/idb.mjs` | the Web IDL interfaces, structured clone, and one task per turn of Node's event loop |
| `wpt/run-one.mjs` | gives Node the globals that tests need, then loads WPT's own `testharness.js` and the unmodified test |
| `wpt/manifest.json` | files that can't run in Node, with reasons |

WPT is expected in `/opt/src/wpt` and fakeIndexedDB in `/opt/src/fakeIndexedDB` (`WPT` and `FAKE_INDEXEDDB` change that). Running
WPT in Node with browser globals filled in follows fakeIndexedDB's runner (Apache-2.0). None of its IndexedDB code is used.

Departures from the spec's text are listed at the top of `Connections.lean`, `Engine.lean` and `Tx.lean`. Most have a switch in
`setReadings()`.
