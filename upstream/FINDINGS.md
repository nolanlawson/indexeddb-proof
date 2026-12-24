# Findings

**Priorities are in [TRACKER.md](TRACKER.md)**, sorted, with what isn't worth filing. This file has the details, in no particular order.

**To reproduce a browser bug:** open the file linked at the top of its entry in a normal window. Private windows and online playgrounds hide some of them. B9 (the older page), B10 and B14 need a second visit, as the page says. B13 needs Chromium started with `--enable-features=IdbSqliteBackingStore`, and B14 shows only some of the time. The page shows the expected result above the actual one. `node repro/run.mjs` opens every page, but with its defaults it does not show B13 (set `CHROME_ARGS` to that flag) and usually not B14.

Filed so far: B1 (Mozilla 2108591), B2 (WebKit 337283), B3 (Mozilla 2109082), B7 (Chromium 599828642), B8 (Chromium 599828640), B9 (WebKit 337402), B12 (Mozilla 2109447), B11 (WebKit 337409), B13 (Chromium 600036584). Browsers: Chromium 161.0.8219.4, Firefox 162.0.1, WebKit 27.2, as built by Playwright on Linux.
The WebKit build is not Safari, but the code blamed below is shared code on WebKit's main branch.
`node repros.mjs` shows B1-B6 in plain JavaScript (10 of 10 runs each, in private and on-disk profiles). `node wpt/run.mjs` runs draft WPT tests with the real testharness.js.

## Browser bugs

### B1. Firefox: a transaction with a failed request commits after `commit()` — FILED
**Repro:** [B1-commit-after-failed-request.html](repro/B1-commit-after-failed-request.html). Expected `abort, keys: [1]`. Actual: Firefox `complete, keys: [1,2]`.

Filed as [Mozilla 2108591](https://bugzilla.mozilla.org/show_bug.cgi?id=2108591) on 21 December 2026.
`put(a); add(duplicate); put(b); commit()` fires `complete` and keeps both puts. The spec, Chromium and WebKit abort and keep nothing.
- Spec: the commit steps abort this program on every possible timing, also read literally. (The note on `commit()` says so too, but it is not normative.)
- When `commit()` is called in a success handler just after the failing `add()`, Firefox completes too, but the text allows that: see S3.
- Cause (read in the source, not tested with a patch): `ActorsParent.cpp`, `CommitOrAbort` compares the last failed request with the last request before the commit, for equality, so an earlier failure is ignored. `IDBTransaction.cpp`, `SendCommit` is also off by one when `commit()` is called in one of the transaction's own handlers.
- WPT misses it because the failing `add()` in `idb-explicit-commit.any.js` is the last request.
- Found by: random programs compared with the Lean model.
- Known? No match. Closest: Mozilla 1833219 (partial commit, but an automatic one that comes too early, caused by a nested event loop; its pending patch D326545 does not touch the check blamed here), 2080749 (requests after a quota error), and closed intermittent failures of the WPT test (1609104, 1609957, 1611597, 1738619, 1738620, 1747554).
- Draft test: `wpt/idb-explicit-commit-pending-failure.any.js`.

### B2. WebKit: an index cursor returns old records again after a change to the store — FILED
**Repro:** [B2-index-cursor-repeats-records.html](repro/B2-index-cursor-repeats-records.html). Expected `[1,2,3]`. Actual: WebKit `[1,2,3,2]`.

Filed as [WebKit 337283](https://bugs.webkit.org/show_bug.cgi?id=337283) on 22 December 2026. **Not seen in Safari Technology Preview 27.0**, only in GNOME Web and Playwright's WebKit: see [below](#is-it-only-playwrights-webkit).
With index records 1/1 1/2 2/3 3/4 4/5, one `cursor.update()` at 1/1 that changes no key gives 1/1 1/2 2/3 **1/2** 3/4 **1/2** 4/5 **1/2**. A `put`, `delete` or `update` triggers it if records **with the same index key** are still to come. It is not seen if every record is updated, if index keys are unique, or with `prevunique` (`node ../review/webkit-trigger.mjs`). Object store cursors are not affected.
- **Only with on-disk (SQLite) storage.** WebKit's in-memory store has its own cursor code and gives the right answer. In GNOME Web 46.5 and 49.2 (both WebKitGTK 2.52.6) the bug shows in a normal window over `http://` and `file://`, but not in an incognito window or in a cross-site iframe, as in many online code playgrounds. Playwright's default WebKit profile does show it. Safari Technology Preview does not show it, and released Safari was not tested.
- Spec: "iterate a cursor" only finds records after the current position.
- Cause (read in the source, not tested with a patch): `SQLiteIDBCursor::internalFetchNextRecord` steps `m_preIndexStatement` (remaining records with the same key) before the main statement on every fetch, also after it returned `SQLITE_DONE`. SQLite restarts a finished statement when it is stepped again.
- Found by: random programs compared with the Lean model.
- Known? No match. Closest, to cite when filing: 178995 and 192987 (both open; records *skipped* after `update()`, and both repros now pass), 178380 and 190917/207437 (the same symptom; the fix added this statement), 319640 (unique cursor on an empty range).
- Draft test: `wpt/idbcursor-index-changed-while-iterating.any.js`.

### B3. Firefox: `advance(n)` counts duplicates on `nextunique` and `prevunique` cursors — FILED
**Repro:** [B3-advance-counts-duplicates.html](repro/B3-advance-counts-duplicates.html). Expected `x/1, z/4`. Actual: Firefox `x/1, y/3`.

Filed as [Mozilla 2109082](https://bugzilla.mozilla.org/show_bug.cgi?id=2109082) on 22 December 2026.
With index records 1/1 2/2 2/3 3/4, `advance(2)` from 1/1 on a `nextunique` cursor gives 2/3: not the second key, and not the first record of its key either. Expected 3/4.
- Spec: "iterate a cursor" repeats its find step `count` times, and for the unique directions each one moves to another key.
- Cause (read in the source): `ActorsParent.cpp`, `ContinueOp::DoDatabaseWork` steps over `count` rows without comparing keys.
- WPT has no test that combines `advance()` with a unique direction and duplicate keys.
- Found by: random programs compared with the Lean model.
- Known? No match in Bugzilla titles or comments.
- Draft test: `wpt/idbcursor-advance-unique.any.js`.

### B4. Firefox, WebKit and, in one case, Chromium: `transaction.error` is wrong when a request fails after `commit()`
**Repro:** [B4-txn-error-after-commit.html](repro/B4-txn-error-after-commit.html). Expected `ConstraintError`. Actual: Firefox `AbortError`, WebKit `null`.

**Repro:** [B4-txn-error-after-commit-preventdefault.html](repro/B4-txn-error-after-commit-preventdefault.html). Expected `ConstraintError`. Actual: Chromium `UnknownError`, Firefox `AbortError`, WebKit `null`.

**Chromium backend: both** LevelDB (the on-disk default) and SQLite.

`add(duplicate); commit()` aborts in every browser, as it should, but `transaction.error` should then be the request's ConstraintError:

| `onerror` handler | Expected | Chromium | Firefox | WebKit |
|---|---|---|---|---|
| None | ConstraintError | ConstraintError (correct) | AbortError | null |
| Calls `preventDefault()` | ConstraintError | UnknownError | AbortError | null |

- Known? **Partly.** Mozilla 1707986 (UNCONFIRMED) reports AbortError for quota errors: add this case there. Chromium 40179473 (fixed 2021) was the same symptom for quota; the `preventDefault()` case looks new. WebKit: no match.
- Draft test: `wpt/idb-explicit-commit-error.any.js`. Its second test also needs #489 fixed.

### B5. WebKit: `commit()` in an `onerror` handler aborts the transaction
**Repro:** [B5-commit-in-onerror.html](repro/B5-commit-in-onerror.html). Expected `complete` by the steps, `abort` by the prose. Actual: Chromium and Firefox `complete`, WebKit `abort`.

Not a Chromium bug: Chromium commits on both LevelDB and SQLite.

`add(duplicate).onerror = () => tx.commit()` completes per spec and in Chromium and Firefox; WebKit aborts. The WebKit source does this on purpose, and the spec behaviour surprises people too: `commit()` here cancels the abort. It may be better to raise it with the spec (see S1).

**Update, 21 Dec 2026:** treat this as a spec inconsistency first: the lifetime prose ("not handled by script") and the 2018 agreement in #242 say abort, while "fire an error event" says commit. WebKit's `IDBTransaction::commit()` deliberately ignores the call when `willAbortTransactionAfterDispatchingEvent()`. `add(dup); commit()` aborts in all three browsers. Recommendation: change the prose to match the steps (one sentence, one engine to change), and quote the 2018 agreement in the issue. Then this becomes a WebKit bug. Not filed yet; see the report's section "commit() in onerror".
- Known? No match.

### B6. Chromium: `transaction.error` is set after an explicit `abort()` in `onerror`
**Repro:** [B6-txn-error-after-abort.html](repro/B6-txn-error-after-abort.html). Expected `null`. Actual: Chromium `ConstraintError`.

**Chromium backend: both** LevelDB (the on-disk default) and SQLite.

Expected null ("abort()" sets no error). Known? No match.

### B7. Chromium: a cursor that has run past the end keeps its `key` and `primaryKey` — FILED
Filed as [Chromium 599828642](https://issues.chromium.org/issues/599828642) on 22 December 2026.

**Repro:** [B7-finished-cursor-key.html](repro/B7-finished-cursor-key.html). Expected both `undefined`. Actual: Chromium `1` and `1`.

**Chromium backend: both** LevelDB (the on-disk default) and SQLite.

Per spec `key` becomes undefined, as in Firefox and WebKit. Shown by `node finished-cursor.mjs`.
- Found by: proof work. Checking the model against the text for the theorem "`advance(n)` equals n times `continue()`" led to S6, and running that in browsers led here. The random tests drop a cursor once it is finished, so they could not see it.
- Known? **Yes, as an old bug marked fixed**: Chromium 40660722 (2011, fixed 2012), "Attributes for a cursor 'run past the end' should be undefined". It was probably never fixed: from reading [the patch](https://bugs.webkit.org/show_bug.cgi?id=83492), it updates the attributes only when the result is a cursor, and its test doesn't check them at the end.
- WPT has no test for it. Chrome 162.0.8233.0 passes every cursor test on wpt.fyi (22 December 2026), and Chromium's own `cursor-finished.js` checks only that methods throw.

### B8. Chromium: a cursor misses a record added after the last one — FILED
Filed as [Chromium 599828640](https://issues.chromium.org/issues/599828640) on 22 December 2026.

**Repro:** [B8-cursor-misses-new-record.html](repro/B8-cursor-misses-new-record.html). Expected `[1,2,3,4,5]`. Actual: Chromium `[1,2,3,4]`.

**Chromium backend: LevelDB only** (the on-disk default). Correct on SQLite, so also in Incognito.

Walk 4 records and, at the last one, `put()` a record after it. `continue()` then says the cursor is finished. The spec, Firefox and WebKit return the new record.
- Spec: [a cursor's position](https://github.com/w3c/IndexedDB/blob/f9f83f196f8501429282ff1747ebcbe35d41381a/index.bs#L1476-L1486) says the records may change during iteration, and the next step returns the lowest key greater than the last.
- Of 2 to 80 records, only 2, 3, 8, 18, 38 and 78 work: prefetching starts on the third `continue()`, in batches of 5, 10, 20 and 40, and the bug needs a batch that runs past the last record.
- SQLite was checked both in memory and on disk (`--enable-features=IdbSqliteBackingStore`).
- Object store and index cursors, all four directions. Seen with 4-7 and 9-14 records, not with 2, 3 or 8. Adding the record one step earlier works, and so does `advance(1)` for every step.
- Cause (read in the source, not tested with a patch): from the third `continue()` the renderer prefetches. If that reaches the end, the backend sets `reached_end_during_prefetch_`. A `put()` should undo the prefetch, but [`ResetPrefetchCache`](https://github.com/chromium/chromium/blob/f9b93a49b0146ef3cfea07ba4887c57c1d01cedf/third_party/blink/renderer/modules/indexeddb/idb_cursor.cc#L668-L680) returns early when the prefetched records are all used, so the backend is never told and [still believes it is at the end](https://github.com/chromium/chromium/blob/f9b93a49b0146ef3cfea07ba4887c57c1d01cedf/content/browser/indexed_db/instance/cursor.cc#L314-L317). With 8 records the prefetch of 5 ends exactly on the last one without noticing the end, which fits. Why SQLite is not affected was not looked into.
- Found by: random programs compared with the Lean model, seed 301957 of `data.mjs ... cursor`, once Chromium was run on disk.
- Known? No match in the Chromium tracker's search or on the web. Closest: 40346346 (2014), a different order of events in the same prefetch code.

### B9. WebKit: a stored slice of a blob comes back as the whole blob — FILED, WebKit 337402
**Repro:** [B9-slice-stored-whole-worker.html](repro/B9-slice-stored-whole-worker.html): one visit, no reopening. Expected `234`. Actual: WebKit `0123456789` (Playwright 20 of 20, GNOME Web 49.2 3 of 3, and Safari Technology Preview). Filed as [WebKit 337402](https://bugs.webkit.org/show_bug.cgi?id=337402) on 23 December 2026. The older [B9-slice-stored-whole.html](repro/B9-slice-stored-whole.html) needs the tab closed and reopened.

`put(blob.slice(2, 5))` saves all of `blob`. `size` still says 3. It looks right while the original slice is still in memory, because [`get` prefers the blob in memory to the file](https://github.com/WebKit/WebKit/blob/59adda4ec01883de8230f8405ea12c6bf42102e2/Source/WebCore/platform/network/BlobRegistryImpl.cpp#L229-L247). Closing the tab, terminating the worker that wrote it, or garbage collection each end that.
- Cause (read in the source): [`populateBlobsForFileWriting`](https://github.com/WebKit/WebKit/blob/59adda4ec01883de8230f8405ea12c6bf42102e2/Source/WebCore/platform/network/BlobRegistryImpl.cpp#L347-L367) adds each item's whole data or file, and ignores the item's offset and length.
- Known? Not as wrong data. [WebKit 291985](https://bugs.webkit.org/show_bug.cgi?id=291985) (2025, "Storing sliced Files in IndexedDB is very slow") very likely has the same cause, since every slice writes the whole file. Firefox has a different bug with the same effect, only for slices of blobs read from IndexedDB: [Mozilla 2106253](https://bugzilla.mozilla.org/show_bug.cgi?id=2106253), reported 16 December 2026 with a WPT (`blob-slice-put.any.js`). We found that one too, so it needs no report. The WPT reads the slice back in the same page, so it can't catch WebKit's. One that writes from a worker and terminates it could.

### B10. WebKit: a new blob comes back with the contents of a deleted one — KNOWN, WebKit 333363
**Repro:** [B10-blob-gets-deleted-contents.html](repro/B10-blob-gets-deleted-contents.html): open it, close the tab, open it again. Expected `new`. Actual: WebKit `old`.

Put a blob and delete it (or replace it) in the same transaction. The next new blob, in that transaction or a later one, is saved with the first one's contents. Its own data is lost.
- Cause (read in the source): files are named after a [SQLite row ID](https://github.com/WebKit/WebKit/blob/59adda4ec01883de8230f8405ea12c6bf42102e2/Source/WebCore/Modules/indexeddb/server/SQLiteIDBBackingStore.cpp#L2050), which is used again once the last row is deleted. At commit, [removed files are deleted before new ones are moved into place](https://github.com/WebKit/WebKit/blob/59adda4ec01883de8230f8405ea12c6bf42102e2/Source/WebCore/Modules/indexeddb/server/SQLiteIDBTransaction.cpp#L91-L92), so the removed blob's file is created after all and stays. The next blob gets the same name, the file already exists, and the move fails with only a log message.
- Known? **Yes: [WebKit 333363](https://bugs.webkit.org/show_bug.cgi?id=333363)**, 28 November 2026. It gives no cause, and says the blob must also be read in between. We find that `put` and `delete` alone are enough. Our first search missed it, because it showed only the 25 oldest matches.

### B11. WebKit: a `multiEntry` index on the store's own key path doesn't split arrays — FILED, WebKit 337409
**Repro:** [B11-multientry-on-key-path.html](repro/B11-multientry-on-key-path.html). Expected `[1,2]`. Actual: WebKit `[[1,2]]`.

- Spec: [store a record into an object store](https://github.com/w3c/IndexedDB/blob/f9f83f196f8501429282ff1747ebcbe35d41381a/index.bs#L5778).
- Cause (read in the source): [`createKeyPathArray`](https://github.com/WebKit/WebKit/blob/59adda4ec01883de8230f8405ea12c6bf42102e2/Source/WebCore/bindings/js/IDBBindingUtilities.cpp#L453-L454) returns the store's key as it is when the two key paths are equal, before it looks at `multiEntry`.
- Known? No match on bugs.webkit.org. Filed as [WebKit 337409](https://bugs.webkit.org/show_bug.cgi?id=337409) on 23 December 2026.

### B12. Firefox: a `multiEntry` index on a generated key misses the record — FILED, Mozilla 2109447
**Repro:** [B12-multientry-generated-key.html](repro/B12-multientry-generated-key.html). Expected `[1]`. Actual: Firefox `[]`.

Only while the key is generated: records with an explicit key are indexed, and so are existing records when the index is created later.
- Spec: [the key is injected into the value](https://github.com/w3c/IndexedDB/blob/f9f83f196f8501429282ff1747ebcbe35d41381a/index.bs#L5705) before index keys are extracted.
- Cause (read in the source): Firefox extracts index keys before the key is generated. [Mozilla 1404276](https://bugzilla.mozilla.org/show_bug.cgi?id=1404276) (reported in 2017, fixed in Firefox 126) fixed that for ordinary indexes only: [the `multiEntry` branch](https://github.com/mozilla-firefox/firefox/blob/58d2c916b7bc1944b9cf34f0d74ce909fbe73e65/dom/indexedDB/IDBObjectStore.cpp#L639-L640) isn't given the generated key's path.
- Known? No match in Bugzilla. 1404276 is the one to cite. Filed as [Mozilla 2109447](https://bugzilla.mozilla.org/show_bug.cgi?id=2109447) on 23 December 2026.

### B13. Chromium: a blob reads back empty after an empty blob was aborted — FILED, Chromium 600036584
**Repro:** [B13-blob-empty-after-abort.html](repro/B13-blob-empty-after-abort.html). Expected `size: 5, text: hello`. Actual: Chromium `size: 5, text: ` (nothing).

**Chromium backend: SQLite on disk only** (`--enable-features=IdbSqliteBackingStore`). Correct on LevelDB, and on SQLite in memory.

Put an empty blob, read it back and abort while keeping it. The next blob saved reads as empty: 60 of 60 times. The stored data is fine, and correct after a restart, unless the page has saved the empty-looking blob again.
- Cause (read in the source): an empty blob is [written at once](https://github.com/chromium/chromium/blob/f9b93a49b0146ef3cfea07ba4887c57c1d01cedf/content/browser/indexed_db/instance/sqlite/database_connection.cc#L2317-L2321), so reading it registers its row ID in [`active_blobs_`](https://github.com/chromium/chromium/blob/f9b93a49b0146ef3cfea07ba4887c57c1d01cedf/content/browser/indexed_db/instance/sqlite/database_connection.cc#L2581). The abort also takes back the ID, the next blob gets the same one, and `try_emplace` finds the old, empty entry.
- It needs the page to still have the empty blob. The repro holds it in a top-level `let`, so garbage collection can't affect the result. When nothing holds it, forcing garbage collection after the abort gives the right result.
- Known? No. Searched again on 23 December 2026 without a limit on results, and still wrong in Canary 162.0.8234.0. Related: [Chromium 454824963](https://issues.chromium.org/issues/454824963), a crash in the staging of blobs in the same file, fixed in November 2025. Filed as [Chromium 600036584](https://issues.chromium.org/issues/600036584) on 23 December 2026.

### B14. WebKit: after editing a record, its blob can't be read
**Repro:** [B14-edited-record-blob-unreadable.html](repro/B14-edited-record-blob-unreadable.html): open it, close the tab, open it again. Expected `hello`. Actual: WebKit `NotFoundError`, but **not every time**: in Playwright's WebKit, 12 of 24 runs after closing only the tab, and 15 of 24 after restarting the browser. `repro/run.mjs` gave `hello` 6 of 6 times.

Get a record with a blob, change another field, and put it back. The blob then can't be read in that page. No data is lost: it can be read after the next restart. (A plain reload wasn't tested.) The same happens when a blob is copied to a new record and the old one is deleted.
- Cause: not found. [WebKit 240216](https://bugs.webkit.org/show_bug.cgi?id=240216) (2022) is probably the same bug: a blob saved again after a reload can't be read. Possibly related: [WebKit 331240](https://bugs.webkit.org/show_bug.cgi?id=331240), a stored `File` that can't be read after the tab is closed.

### B15. WebKit: on a full disk, a write from an aborted transaction is saved
**Repro:** `node ../differential/storage-full-disk.mjs` (no page, because it needs a full disk). 3 of 3 times.

In one transaction, put a value too big for the disk, then a small one. Both fail (`UnknownError`, `AbortError`) and the transaction aborts, but the small value is there afterwards. If the small one comes first, it is undone correctly.
- Likely cause, not checked: SQLite rolls back by itself when the disk is full, and the next write then runs outside any transaction.

### Is it only Playwright's WebKit?

No. GNOME Web 49.2 and 46.5 (both WebKitGTK 2.52.6) show B2, B9, B10, B11 and B14 with the same wrong values, 6 of 6 runs each, from `file://` and `http://`, quitting the browser between visits. 

**Safari Technology Preview 27.0** (22627.1.11.19.6, macOS 27.0.1, 22 December 2026) shows B9, B10, B11 and B14 with the same wrong values, in 2 of 2 runs of [safari-check.html](repro/safari-check.html). **It does not show B2.** Released Safari wasn't tested, nor was B15.

Very likely reason for B2: the bug needs `sqlite3_step()` to restart [a query that has finished](https://github.com/WebKit/WebKit/blob/59adda4ec01883de8230f8405ea12c6bf42102e2/Source/WebCore/Modules/indexeddb/server/SQLiteIDBCursor.cpp#L493-L500). SQLite does that by default, but not if it was built with [`SQLITE_OMIT_AUTORESET`](https://www.sqlite.org/compile.html#omit_autoreset). Then the step gives an error, WebKit logs it, and goes on correctly. On the same Mac, `/usr/bin/sqlite3 :memory: 'PRAGMA compile_options'` lists `OMIT_AUTORESET`. (That is the command-line tool. We didn't check the library Safari loads, or test WebKitGTK with such a build.) Playwright's WebKit was also run on both systems: B2 shows on Linux, where it loads the system's SQLite 3.46.1 (automatic restart on, checked directly), and not on the Mac.

**Lesson:** Playwright's WebKit on Linux can differ from Safari because of system libraries. Check WebKit storage bugs on a Mac before filing.

## Chromium's storage backends

Chromium keeps in-memory contexts in SQLite and, by default, on-disk ones in LevelDB (`GetSqliteRolloutStage` in `bucket_context.cc`, the same in 161 and main). Playwright's default context is in memory, so **the fuzzing up to 21 December 2026 tested Chromium's SQLite backend and never LevelDB**.
On 22 December 2026 we ran Canary 162.0.8233.0 (SQLite 3.55.0) on all three: 18,000 data programs and 8,000 transaction programs each, with the backend checked from the files on disk.

| | Data programs that differ | Transactions: only `tx.error` differs | Transactions: anything else |
|---|---|---|---|
| SQLite in memory | 0 | 87 | 0 |
| SQLite on disk | 0 | 87 | 0 |
| LevelDB on disk | 1 (B8) | 86 | 0 |

Left out, as in the report: event order between transactions, and `abort()` refused on an idle, blocked transaction. The `tx.error` differences are B4 and B6.

By bug, from `repro/run.mjs` on Canary on disk: **B8 is LevelDB only. B4, B6 and B7 are the same on LevelDB and SQLite**, and so is `commit()` in `onerror` (B5), where Chromium commits.

### Fuzzing stored data (22 December 2026)

Random programs with values up to 2.5 MB, blobs, files, schema changes and aborts, with reloads, restarts and kills in between. The expected database after every step comes from a small model in plain JavaScript, not Lean (`differential/storage.mjs`).

- **LevelDB:** one difference in 6,137 steps, of the kind in the last point below, which is also the best evidence that the model is right.
- **SQLite:** only B13. **Migration from LevelDB to SQLite** (`stage/MigrateDataToSqliteGentle`): three batches, 650 databases. No LevelDB files were left afterwards, and the only bug was again B13.
- **Firefox:** B12, Mozilla 2106253, and blobs that can't be read after `deleteDatabase()` (not worth a report). With those left out, no difference in 3,189 steps.
- **WebKit:** B9, B10, B11, B14. **Its blob failures are too many to all be checked one by one,** so more may be hidden behind these.
- **Several tabs** (`storage-tabs.mjs`): about 24,000 transactions in four tabs, with tabs closed, the browser killed or the version raised midway. No lost updates, partial transactions or impossible orders in any browser.
- **Storage limits** (`storage-quota.mjs`): Chromium, both backends, is all or nothing in 431 quota failures. **Firefox is not tested**: it ignored our limit, and a really full disk made it fail in ways we couldn't judge. WebKit on a nearly full disk: B15.
- The model doesn't cover the order of errors when an index being built breaks a unique constraint, or its store is deleted meanwhile. The few differences left are of that kind.

## Spec problems

### S1. Aborting inside "fire an error event" can be undone — KNOWN, w3c/IndexedDB#489
Cleanup sets a committing transaction back to inactive. Not mentioned there: `preventDefault()` then rescues a transaction that `commit()` had doomed, and read literally `complete` can fire twice.
Aborted transactions are affected too. A comment on the issue says that aborting needs the same change; the consequences below are not listed there, and came from the proofs:
- `abort()` in the task that created the transaction can be followed by a second `abort()`, with a second abort event.
- The aborted transaction can run at the same time as an overlapping later one.
- An aborted transaction that had requests never finishes again.

`Needs.lean` proves that this one change is necessary for 4 of the 6 transaction theorems, whatever else is changed. No browser accepts the second `abort()` (`node revived.mjs`, 40 of 40 runs each).

### S2. "Fire a success event" carries on after aborting
When a handler throws, the error version says to abort "and terminate these steps". The success version doesn't, so it goes on to commit the transaction it just aborted: read literally, both `abort` and `complete` fire. No browser does this. Found by: exhaustive search of the literal model. Known? No match in the full text of the w3c tracker.

- Only when the throwing handler belongs to the transaction's last request. Otherwise the request list isn't empty and the commit step doesn't apply.
- Origin: [#242](https://github.com/w3c/IndexedDB/pull/242) (commit 671f315, January 2019) added the "commit if the list is empty" step after both abort steps. The error version already said "and terminate these steps", for another reason. The success version didn't need it before.
- Browsers: [S2-throw-in-last-success-handler.html](repro/S2-throw-in-last-success-handler.html) gives only `abort`, with nothing saved, in all three, 10 of 10 runs each.
- WPT: `fire-success-event-exception.any.js` already covers it, though each test ends at `abort`, so it wouldn't reliably notice a later `complete`.

### S3. A request that failed just before `commit()` is forgiven, or not, depending on timing — KNOWN, agreed in w3c/IndexedDB#242
`commit()` waits for the requests that are still being processed, then checks for errors. A request already processed but whose error event hasn't fired is missed, so the same program can abort or complete. Found by: exhaustive search of the model. Known? **Yes.** On 12 Dec 2018 Chromium's engineers and the spec editor [agreed](https://github.com/w3c/IndexedDB/pull/242#issuecomment-446421869) that a transaction may commit only if every error has been handled by the page when `commit()` arrives. That never reached the algorithm, so it is still worth filing as "write down what was agreed". Our first search missed it; the AI review found it. Related: #484 (a TLA+ model by a Servo developer, about counting requests). Draft test: `wpt/idb-explicit-commit-late-failure.any.js`.

### S4. The commit steps contradict their own note about later requests
The commit steps abort at once, and "abort a transaction" gives AbortError to every request whose event hasn't fired. So `put(a); add(duplicate); put(b); commit()` gives `put(b)` an AbortError. The note on `commit()` says that success events "will still fire", and all three browsers do that and abort at the end. Only "abort at the end" is our inference from the browsers. Found by: comparing browsers with the model. Known? No match in the w3c tracker; the other trackers were not searched for it.

### S5. When may a transaction without requests start committing?
A transaction with no requests that is blocked by another one: in Chromium and Firefox `abort()` throws InvalidStateError because it is already committing; WebKit lets it abort. The text allows both. Shown by `node empty.mjs` (20 of 20 runs each). Related remarks are in the comments on #489.

### S6. A finished object store cursor keeps its `primaryKey`
"Iterate a cursor" sets `key` to undefined at the end, but resets the object store position only "if source is an index". `primaryKey` of an object store cursor returns `position`, so it keeps an old value. Which one depends on how the end was reached, since `position` is only stored after the loop: from 1 in records 1, 2, 3 it is 1 after `advance(3)` and 3 after three `continue()`. Firefox and WebKit return undefined. Proved as `text_advance_differs`. Known? No match; #340 (when cursor properties change) is related.

### S7. The next `open()` may go ahead while an upgrade is still running
"Open a database connection" waits "until all previous requests in queue have been processed", but "upgrade a database" sets the processed flag before it fires `upgradeneeded`. The spec's own prose says each request must "run to completion" first. Read literally, WPT's `open-request-queue.any.js` hangs. Suggested fix: drop that step, since #434 later added one at the end. Found by: running WPT on the Lean engine. Known? No match; #434 (closed) is about the opposite case, and #485 (open) would replace the queue.

### S8. The key `[x, x]`, holding the same array twice, is invalid
"Convert a value to a key" adds each array to `seen` to catch cycles, but never removes it, so a second use of the same array counts as a cycle. All three browsers accept the key. Found by: writing out the algorithm; `node ../node/probes.mjs`. Known? No match.

### S9. After an aborted creation, `open()` returns a database with version 0
Read literally the database still exists with version 0, so `open(name)` without a version succeeds and fires no `upgradeneeded`. All three browsers create it again as version 1. #491 (open) asks what the state is after such an abort, without this consequence.

### S10. A getter that calls `abort()` during `put()` revives the transaction
"Clone a value" sets the transaction back to active after cloning, also if a getter has aborted it. Browsers disagree: Chromium returns a request that gets AbortError, Firefox throws AbortError, WebKit returns a request that never gets an event. #476 (open) is about getters in keys.

### S11. A value that can't be cloned leaves the transaction inactive
"Clone" sets the transaction to inactive, then serializes with `?`. If that throws, the step that sets it back to active never runs, so later requests in the same task throw TransactionInactiveError. All three browsers and fakeIndexedDB accept them (10 of 10 runs each). PR #479 handles the same case for keys, not values. Found by: reading the text, 23 Dec 2026. Known? No match in a brief search of the w3c tracker. No WPT test makes another request after a DataCloneError.

### fakeIndexedDB, checked on the same examples (6.2.9, 23 Dec 2026)
- S8: rejects `[x, x]` with DataError, following the text. All three browsers accept it.
- S4: `put(b)` gets AbortError, following the text. All three browsers give it success.
- S10: a getter that aborts during `put()` leads to both `abort` and `complete`, and the data is saved.
- S6: a finished object store cursor keeps its `primaryKey`.

Examples and results: `report/spec/index.html`, run by `report/spec/results.mjs`.

### Known contradictions between the spec and WPT that the Lean engine also ran into
SharedArrayBuffer keys (#506, #508), `databases()` during an upgrade (#442; the fix in #448 comes too late, because the version is already set), aborted upgrades (#473), the count argument of `getAll()` (#493, #515), cleanup (#489).

## What was searched
- **w3c/IndexedDB**: the full text of all 501 issues and pull requests and 1,600 comments, downloaded and searched locally.
- **Mozilla**: titles of all 3,267 bugs in Core::Storage: IndexedDB. Comments for: `mLastRequestBeforeCommit`; explicit commit error; explicit commit ConstraintError; IDBTransaction commit abort preventDefault; transaction.error AbortError commit; commit() partial write; commit() duplicate add complete; nextunique advance; prevunique advance; unique cursor advance; IDBCursor.advance; cursor key undefined after end; cursor primaryKey undefined; cursor exhausted key.
- **AI review** (`../review/REVIEW.md`): searched Bugzilla, WebKit, and GitHub again for B1-B3, and the w3c tracker with wider patterns.
- **WebKit**: titles of IndexedDB bugs 2013-2026. Comments for: SQLiteIDBCursor preIndexStatement; `m_preIndexStatement`; IDBCursor update index backwards; cursor nextunique put during iteration; IDBCursor infinite loop; commit() onerror preventDefault; IDBTransaction commit error null; `willAbortTransactionAfterDispatchingEvent`; cursor.update duplicate records index; cursor visits record twice; transaction.error null abort ConstraintError.
- **Chromium** (through the site's own search, in a browser): indexeddb with commit UnknownError; transaction.error; num_errors_handled; preventDefault commit; transaction error null after abort(); and IDBTransaction.commit; IDBTransaction error abort; IDBCursor key undefined; IDBCursor primaryKey after end; indexeddb cursor key last value null result.
- **Web search** for B1-B4, including Dexie's issues.

S7-S10 were searched for in the w3c tracker (connection queue; previous requests; version 0; same array twice, seen, circular; getters, abort and cloning), and S8 and S10 in the other three as well.

Limits: security bugs are hidden in every tracker, Chromium's search is not exhaustive, and a report in other words could have been missed.
