# What to file, in order

Two lists, browsers and spec, each sorted by what it's worth against what it costs. Work from the top and stop anywhere: everything below "Probably not worth it" can be dropped.
Every report is checked by hand before filing, so few good ones beat many. Details and causes are in [FINDINGS.md](FINDINGS.md) under the same IDs.

We have no evidence of any site hitting these, so harm is a judgement from what the bug does.

## Browser bugs

Everything worth filing is filed: see [Filed](#filed).

**Already reported, worth a comment:** B10 is [WebKit 333363](https://bugs.webkit.org/show_bug.cgi?id=333363). We can add the cause and a shorter repro.

**Probably not worth it**

| Bug | Why not |
|---|---|
| **B14, WebKit:** a blob can't be read after its record is edited | Realistic, but the data is fine after a restart, and we don't know the cause. Probably already reported as [240216](https://bugs.webkit.org/show_bug.cgi?id=240216) |
| **B15, WebKit:** a full disk lets an aborted write through | Serious, but hard to reproduce by hand |
| **B6, Chromium (both backends):** `tx.error` is set after `abort()` in `onerror` | The case is strong, but the harm is tiny: the page called `abort()` itself |
| **B4, all three:** wrong `tx.error` after `commit()` | Three reports and an argument with each vendor, for an error name. The transaction still aborts correctly. If you do only one, WebKit's `null` is the clearest |

**Waiting on the spec:** B5 (`commit()` in `onerror`) and S3 may each show that some browser is wrong. Settle the spec first.

### B6 and B4, if ever
- B6: [B6-txn-error-after-abort.html](repro/B6-txn-error-after-abort.html). Expected `null`, Chromium `ConstraintError`. Spec: [`abort()`](https://w3c.github.io/IndexedDB/#dom-idbtransaction-abort).
- B4: [B4-txn-error-after-commit.html](repro/B4-txn-error-after-commit.html). Expected `ConstraintError`, WebKit `null`, Firefox `AbortError` (comment on [1707986](https://bugzilla.mozilla.org/show_bug.cgi?id=1707986)). Chromium is wrong only [with `preventDefault()`](repro/B4-txn-error-after-commit-preventdefault.html), which also depends on #489.

## Spec issues


The working list, with the case for and against each one, is now the [spec to-do artifact](https://claude.ai/artifact/SonNQhirh8hpNMHBXxkxiK) (`report/spec/index.html`). It adds S11 and orders them a little differently.

| | Issue | Why it matters | Browsers | Effort |
|---|---|---|---|---|
| 1 | **S2:** a throwing success handler aborts, but the steps carry on and may commit | Read literally, `abort` and `complete` both fire | Agree with each other; no change needed | Very low: a PR of a few words |
| 2 | **B5 and S3:** when does a failed request stop `commit()`? | Decides whether data is saved | **Disagree** on B5: Chromium and Firefox commit, WebKit aborts | High: a real discussion, start with an issue |
| 3 | **S4:** the commit steps give AbortError to requests that should succeed, or fail with their own error | The steps contradict the spec's own notes | Agree with each other, against the steps | Medium: issue, then PR. Overlaps with 2 |
| 4 | **S8:** the key `[x, x]` is rejected | Valid keys throw if you follow the text | All accept it | Low |
| 5 | **S7:** the next `open()` may go ahead during an upgrade | An engine that follows the text hangs on a WPT test | Not affected | Low to medium |
| 6 | **S1 and S5:** more effects of [#489](https://github.com/w3c/IndexedDB/issues/489) | Shows that the known bug is worse than reported | Mostly not affected | Very low: a comment |

**Probably not worth it**

| Issue | Why not |
|---|---|
| **S10:** a getter that aborts during `put()` | Browsers disagree, but nobody does this. [#476](https://github.com/w3c/IndexedDB/issues/476) already covers getters |
| **S9:** version 0 after an aborted creation | All browsers do the sensible thing, and [#491](https://github.com/w3c/IndexedDB/issues/491) is open |
| **S6:** a finished object store cursor keeps its `primaryKey` | Tiny. Related to B7 (Chromium 599828642) |

- B5 repro: [B5-commit-in-onerror.html](repro/B5-commit-in-onerror.html).
- S3: [#242](https://github.com/w3c/IndexedDB/pull/242#issuecomment-446421869) agreed on an answer in 2018, but it never reached the steps. It also bears on B5, so raise the two together.
- S4 includes `request.error`: all browsers give the failed request its own error, where the steps seem to give AbortError.

## Filed

- B1, Firefox: `commit()` saves a transaction that should abort: [Mozilla 2108591](https://bugzilla.mozilla.org/show_bug.cgi?id=2108591)
- B2, WebKit: an index cursor repeats records after a write: [WebKit 337283](https://bugs.webkit.org/show_bug.cgi?id=337283). Not seen in Safari Technology Preview, because of how Apple builds SQLite. Said so on the bug
- B3, Firefox: `advance(n)` counts duplicates on unique cursors: [Mozilla 2109082](https://bugzilla.mozilla.org/show_bug.cgi?id=2109082)
- B7, Chromium (both backends): a finished cursor keeps its `key` and `primaryKey`: [Chromium 599828642](https://issues.chromium.org/issues/599828642)
- B9, WebKit: a stored slice comes back as the whole blob: [WebKit 337402](https://bugs.webkit.org/show_bug.cgi?id=337402). Confirmed in Safari Technology Preview
- B12, Firefox: a `multiEntry` index misses records with generated keys: [Mozilla 2109447](https://bugzilla.mozilla.org/show_bug.cgi?id=2109447)
- B11, WebKit: a `multiEntry` index on the store's own key path doesn't split arrays: [WebKit 337409](https://bugs.webkit.org/show_bug.cgi?id=337409)
- B13, Chromium (SQLite on disk only): a blob reads as empty after an aborted empty blob: [Chromium 600036584](https://issues.chromium.org/issues/600036584)
- B8, Chromium (LevelDB only): a cursor misses a record added after the last one: [Chromium 599828640](https://issues.chromium.org/issues/599828640)

## Later, maybe

Fuzz Ladybird and Servo. Test Firefox at its storage limit, and WebKit's blobs again once B9 and B10 are fixed. The rest of this list is done: see "Fuzzing stored data" in FINDINGS.md.

## Testing the repros

Open the files in [`repro/`](repro/) in a normal window, not a private one or an online playground, or run `node repro/run.mjs`.
Results are from Chromium 161 and 162.0.8233.0 (Canary), Firefox 162.0.1 and Playwright's WebKit 27.2 on Linux, on disk. Chromium's SQLite backend is `--enable-features=IdbSqliteBackingStore`. The WebKit bugs also show in GNOME Web 49.2 and 46.5. Safari Technology Preview 27.0 shows B9, B10, B11 and B14, but not B2 ([safari-check.html](repro/safari-check.html)).
