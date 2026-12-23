# What to file, and what has been filed

Tick a box when it is filed and add the link. Details, causes and searches are in [FINDINGS.md](FINDINGS.md), under the IDs given here.
Each repro in [`repro/`](repro/) is a page to open directly. **Use a normal window, not a private one or an online playground:** some of these bugs need on-disk storage. `node repro/run.mjs` runs them all.
Results are from Chromium 161 and 162.0.8233.0 (Canary), Firefox 162.0.1 and Playwright's WebKit 27.2 on Linux, on disk. Safari itself is untested.
Chromium bugs name the storage backend, checked on Canary on disk: LevelDB is the default, SQLite is `--enable-features=IdbSqliteBackingStore`. Incognito always uses SQLite.

## Filed

- [x] B1, Firefox: `commit()` saves a transaction that should abort: [Mozilla 2108591](https://bugzilla.mozilla.org/show_bug.cgi?id=2108591)
- [x] B2, WebKit: an index cursor repeats records after a write: [WebKit 337283](https://bugs.webkit.org/show_bug.cgi?id=337283)
- [x] B3, Firefox: `advance(n)` counts duplicates on unique cursors: [Mozilla 2109082](https://bugzilla.mozilla.org/show_bug.cgi?id=2109082)

## Browser bugs to file

- [ ] **B8, Chromium: a cursor misses a record added after the last one.** The most important one left: a walk silently skips data.
  - Repro: [chromium-cursor-misses-new-record.html](repro/chromium-cursor-misses-new-record.html). Expected `[1,2,3,4,5]`, Chromium `[1,2,3,4]`.
  - **Backend: LevelDB only.** Correct with SQLite, so also in Incognito.
  - Spec: [iterate a cursor](https://w3c.github.io/IndexedDB/#iterate-a-cursor) searches the current records on every step.
  - Mention [40346346](https://issues.chromium.org/issues/40346346) (2014), an earlier prefetch bug in the same code.
- [ ] **B7, Chromium: a finished cursor keeps its `key` and `primaryKey`.** Low severity.
  - Repro: [finished-cursor-key.html](repro/finished-cursor-key.html). Expected both `undefined`, Chromium `1` and `1`.
  - **Backend: both** LevelDB and SQLite, with the same result.
  - Spec: [iterate a cursor](https://w3c.github.io/IndexedDB/#iterate-a-cursor), "If found record is not defined". For an object store cursor the text resets only `key` (see S6), so lead with `key`.
  - Cite [40660722](https://issues.chromium.org/issues/40660722), the same bug, marked fixed in 2012.
- [ ] **B4, WebKit: `transaction.error` is `null` when a request fails after `commit()`.** Low severity.
  - Repro: [txn-error-after-commit.html](repro/txn-error-after-commit.html). Expected `ConstraintError`, WebKit `null`.
  - Spec: [asynchronously execute a request](https://w3c.github.io/IndexedDB/#async-execute-request), step 5.3, passes the request's error to "abort a transaction".
- [ ] **B4, Firefox: the same, but `AbortError`.** Low severity. Comment on [1707986](https://bugzilla.mozilla.org/show_bug.cgi?id=1707986), which reports it for full storage.
  - Same repro. Expected `ConstraintError`, Firefox `AbortError`.
- [ ] **B4, Chromium: the same, but `UnknownError`, and only if `onerror` calls `preventDefault()`.** Low severity.
  - Repro: [txn-error-after-commit-preventdefault.html](repro/txn-error-after-commit-preventdefault.html). Expected `ConstraintError`.
  - **Backend: both** LevelDB and SQLite, with the same result.
- [ ] **B6, Chromium: `transaction.error` is set after `abort()` in `onerror`.** Low severity.
  - Repro: [txn-error-after-abort.html](repro/txn-error-after-abort.html). Expected `null`, Chromium `ConstraintError`.
  - **Backend: both** LevelDB and SQLite, with the same result.
  - Spec: [`abort()`](https://w3c.github.io/IndexedDB/#dom-idbtransaction-abort) runs "abort a transaction" with null.

## Spec

- [ ] **S2**, PR: "fire a success event" lacks "and terminate these steps" after aborting.
- [ ] **B5**, issue: does `commit()` in `onerror`, without `preventDefault()`, commit or abort? Repro: [commit-in-onerror.html](repro/commit-in-onerror.html). Chromium (both backends) and Firefox commit, WebKit aborts. The answer may add a browser bug.
- [ ] **S3**, issue: write down what [#242](https://github.com/w3c/IndexedDB/pull/242#issuecomment-446421869) agreed about a failure just before `commit()`. May add a Firefox bug.
- [ ] **S4**, issue: the commit steps contradict their own note about later requests.
- [ ] **S7**, issue: the next `open()` may go ahead during an upgrade.
- [ ] **S8**, issue: the key `[x, x]` is rejected.
- [ ] **S6**, issue, minor: a finished object store cursor keeps its `primaryKey`.
- [ ] **S1** and **S5**, comment on [#489](https://github.com/w3c/IndexedDB/issues/489): more effects of the cleanup bug, and idle transactions.
- [ ] **S9**, comment on [#491](https://github.com/w3c/IndexedDB/issues/491): version 0 after an aborted creation.
- [ ] **S10**, comment on [#476](https://github.com/w3c/IndexedDB/issues/476): a getter that aborts during `put()`. Browsers disagree.

## Later

- [ ] Fuzz Ladybird and Servo.
- [ ] Fuzz what the random programs leave out: large values and blobs, closing and reopening, several tabs, storage limits, and Chromium's migration from LevelDB to SQLite.
