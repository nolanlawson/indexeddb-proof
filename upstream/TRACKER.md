# What to file, in order

Two lists, browsers and spec, each sorted by what it's worth against what it costs. Work from the top and stop anywhere: everything below "Probably not worth it" can be dropped.
Every report is checked by hand before filing, so few good ones beat many. Details and causes are in [FINDINGS.md](FINDINGS.md) under the same IDs.

- **Harm:** could it break a real site? We have no evidence of any site hitting these, so this is a judgement from what the bug does.
- **Case:** how clear is it that the browser is wrong? Strong means the spec and the other engines agree.

## Browser bugs

| | Bug | Harm | Case | Effort | Advice |
|---|---|---|---|---|---|
| 1 | **B8, Chromium (LevelDB only):** a cursor misses a record added after the last one | Medium: silently skips data, but only in a narrow case | Strong: spec, Firefox, WebKit and Chromium's SQLite backend agree | Low: one report, clear repro | **File** |
| 2 | **B7, Chromium (both backends):** a finished cursor keeps its `key` | Low | Strong: Firefox and WebKit agree, and Chromium marked it fixed in 2012 | Low | Optional |

**Probably not worth it**

| Bug | Why not |
|---|---|
| **B6, Chromium (both backends):** `tx.error` is set after `abort()` in `onerror` | The case is strong, but the harm is tiny: the page called `abort()` itself |
| **B4, all three:** wrong `tx.error` after `commit()` | Three reports and an argument with each vendor, for an error name. The transaction still aborts correctly. If you do only one, WebKit's `null` is the clearest |

**Waiting on the spec:** B5 (`commit()` in `onerror`) and S3 may each show that some browser is wrong. Settle the spec first.

**About LevelDB:** Chromium is moving on-disk storage to SQLite, which would fix B8 by itself. In the source of 22 December 2026 LevelDB is still the default for new and existing data, and we found no date for the switch. Say so in the report and let them decide.

### B8
- Repro: [B8-cursor-misses-new-record.html](repro/B8-cursor-misses-new-record.html). Expected `[1,2,3,4,5]`, Chromium `[1,2,3,4]`. Doesn't reproduce in Incognito, which uses SQLite.
- The narrow case: at least 4 records, walked with `continue()`, and the new record is added while on the last one. For example, a queue whose handler adds more work.
- Spec: [a cursor's position](https://w3c.github.io/IndexedDB/#cursor-position) ([source](https://github.com/w3c/IndexedDB/blob/f9f83f196f8501429282ff1747ebcbe35d41381a/index.bs#L1476-L1486)) says outright that the records may change during iteration, and that the next step returns the lowest key greater than the last. The steps of [iterate a cursor](https://w3c.github.io/IndexedDB/#iterate-a-cursor) agree: they fetch the list of records on every call.
- Works with 2, 3, 8, 18, 38 and 78 records, out of 2 to 80: prefetching starts on the third `continue()`, in batches of 5, 10, 20 and 40, and the bug needs a batch that runs past the last record.
- Mention [40346346](https://issues.chromium.org/issues/40346346) (2014), an earlier prefetch bug in the same code.

### B7
- Repro: [B7-finished-cursor-key.html](repro/B7-finished-cursor-key.html). Expected both `undefined`, Chromium `1` and `1`.
- Spec: [iterate a cursor](https://w3c.github.io/IndexedDB/#iterate-a-cursor), "If found record is not defined". For an object store cursor the text resets only `key` (see S6), so lead with `key`.
- Cite [40660722](https://issues.chromium.org/issues/40660722), the same bug, marked fixed in 2012.

### B6 and B4, if ever
- B6: [B6-txn-error-after-abort.html](repro/B6-txn-error-after-abort.html). Expected `null`, Chromium `ConstraintError`. Spec: [`abort()`](https://w3c.github.io/IndexedDB/#dom-idbtransaction-abort).
- B4: [B4-txn-error-after-commit.html](repro/B4-txn-error-after-commit.html). Expected `ConstraintError`, WebKit `null`, Firefox `AbortError` (comment on [1707986](https://bugzilla.mozilla.org/show_bug.cgi?id=1707986)). Chromium is wrong only [with `preventDefault()`](repro/B4-txn-error-after-commit-preventdefault.html), which also depends on #489.

## Spec issues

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
| **S6:** a finished object store cursor keeps its `primaryKey` | Tiny. Mention it if you file B7 |

- B5 repro: [B5-commit-in-onerror.html](repro/B5-commit-in-onerror.html).
- S3: [#242](https://github.com/w3c/IndexedDB/pull/242#issuecomment-446421869) agreed on an answer in 2018, but it never reached the steps. It also bears on B5, so raise the two together.
- S4 includes `request.error`: all browsers give the failed request its own error, where the steps seem to give AbortError.

## Filed

- B1, Firefox: `commit()` saves a transaction that should abort: [Mozilla 2108591](https://bugzilla.mozilla.org/show_bug.cgi?id=2108591)
- B2, WebKit: an index cursor repeats records after a write: [WebKit 337283](https://bugs.webkit.org/show_bug.cgi?id=337283)
- B3, Firefox: `advance(n)` counts duplicates on unique cursors: [Mozilla 2109082](https://bugzilla.mozilla.org/show_bug.cgi?id=2109082)

## Later, maybe

Fuzz Ladybird and Servo. Fuzz what was left out: large values and blobs, reopening, several tabs, storage limits, and Chromium's migration from LevelDB to SQLite.

## Testing the repros

Open the files in [`repro/`](repro/) in a normal window, not a private one or an online playground, or run `node repro/run.mjs`.
Results are from Chromium 161 and 162.0.8233.0 (Canary), Firefox 162.0.1 and Playwright's WebKit 27.2 on Linux, on disk. Chromium's SQLite backend is `--enable-features=IdbSqliteBackingStore`. Safari itself is untested.
