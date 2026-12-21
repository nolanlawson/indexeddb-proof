// Runs one WPT file in this process: node run-one.mjs FILE [VARIANT]. Prints one line of JSON at the end.
// IDB_ENGINE=fake runs it on fakeIndexedDB instead. IDB_READINGS={"serial":false} changes the reading of the spec.
//
// The idea of giving Node the globals the tests need comes from fakeIndexedDB's runner (src/test/web-platform-tests,
// Apache-2.0). This one loads WPT's own testharness.js and unmodified test files, instead of a small rewrite of the harness.
import { existsSync, readFileSync } from "node:fs";
import { dirname, resolve } from "node:path";
import { runInThisContext } from "node:vm";
import { pathToFileURL } from "node:url";
const ROOT = process.env.WPT ?? "/opt/src/wpt", FAKE = process.env.FAKE_INDEXEDDB ?? "/opt/src/fakeIndexedDB";
const [file, variant = "", limit = "10000"] = process.argv.slice(2), path = `${ROOT}/IndexedDB/${file}`, text = readFileSync(path, "utf8");
const define = (name, value) => Object.defineProperty(globalThis, name, { value, writable: true, configurable: true, enumerable: false });

// ---- The IndexedDB under test, and the DOM classes that belong to it.
let Event, EventTarget;
if (process.env.IDB_ENGINE === "fake") {
  await import(pathToFileURL(`${FAKE}/auto/index.mjs`));
  Event = (await import(pathToFileURL(`${FAKE}/build/esm/lib/FakeEvent.js`))).default; EventTarget = (await import(pathToFileURL(`${FAKE}/build/esm/lib/FakeEventTarget.js`))).default;
  define("Event", Event);
} else {
  const { indexedDB, setReadings, ...classes } = await import("../lib/index.mjs"); ({ Event, EventTarget } = classes);
  for (const [name, value] of Object.entries(classes)) define(name, value);
  Object.defineProperty(globalThis, "indexedDB", { get: () => indexedDB, configurable: true, enumerable: true });
  if (process.env.IDB_READINGS) setReadings(JSON.parse(process.env.IDB_READINGS));
}

// ---- A global object like a worker's: no document. Errors that nobody caught become `error` events, as in browsers.
const own = await import("../lib/events.mjs"), globalTarget = own.setSlot({}, new own.Target(globalThis));
for (const m of ["addEventListener", "removeEventListener"]) define(m, (...a) => own.EventTarget.prototype[m].apply(globalFacade, a));
const globalFacade = {}; own.setSlot(globalFacade, globalTarget);
const tell = (type, fields) => own.dispatch(globalTarget, Object.assign(new own.Event(type), fields));
define("self", globalThis);
define("location", new URL(`${file.includes(".https.") ? "https" : "http"}://web-platform.test/IndexedDB/${file.replace(/\.js$/, ".worker.html")}${variant}`));
define("GLOBAL", { isWindow: () => false, isWorker: () => true, isShadowRealm: () => false });
define("crossOriginIsolated", existsSync(`${path}.headers`));
define("reportError", (error) => {  if (process.env.DEBUG) console.error(error); if (globalThis.onerror) globalThis.onerror(`${error}`, "", 0, 0, error); tell("error", { message: `Uncaught ${error}`, error, filename: file, lineno: 0, colno: 0 }); });
const realFetch = fetch;
define("fetch", async (url) => (`${url}`.startsWith("blob:") ? realFetch(url) : new Response(readFileSync(ROOT + new URL(url, location).pathname))));
// Node has blobs but not this older way to read them.
define("FileReader", class FileReader extends EventTarget {
  #read(promise) { promise.then((r) => { this.result = r; const e = new Event("loadend"); this.onload?.(e); this.onloadend?.(e); }, (e) => { this.error = e; this.onerror?.(new Event("error")); }); }
  readAsArrayBuffer(blob) { this.#read(blob.arrayBuffer()); }
  readAsText(blob) { this.#read(blob.text()); }
});
// structured-clone.any.js makes one of each of these while it loads. These classes are only names, so the subtests about
// them fail, but the file's other subtests can run.
for (const name of ["DOMMatrix", "DOMMatrixReadOnly", "DOMPoint", "DOMPointReadOnly", "DOMRect", "DOMRectReadOnly", "ImageData"])
  if (!(name in globalThis)) define(name, class { static { Object.defineProperty(this, "name", { value: name }); } data = []; });
process.on("uncaughtException", (e) => reportError(e));
process.on("unhandledRejection", (reason) => tell("unhandledrejection", { reason }));

// ---- Load the harness, the files that the test asks for, and the test, as classic scripts.
const load = (p) => runInThisContext(readFileSync(p, "utf8"), { filename: p });
// wptserve has this alias too.
const find = (src) => (src === "/resources/WebIDLParser.js" ? `${ROOT}/resources/webidl2/lib/webidl2.js` : src.startsWith("/") ? ROOT + src : resolve(dirname(path), src));
load(`${ROOT}/resources/testharness.js`);
class DedicatedWorkerGlobalScope { static [Symbol.hasInstance](x) { return x === globalThis; } }  // idlharness.js asks; must come after testharness.js
define("DedicatedWorkerGlobalScope", DedicatedWorkerGlobalScope);
const title = /^\/\/\s*META:\s*title=(.+)$/m.exec(text); if (title) define("META_TITLE", title[1]);

const STATUS = ["PASS", "FAIL", "TIMEOUT", "NOTRUN", "PRECONDITION_FAILED"], HARNESS = ["OK", "ERROR", "TIMEOUT", "PRECONDITION_FAILED"];
let finished = false;
add_completion_callback((tests, status) => {
  if (finished) return; finished = true;
  const line = JSON.stringify({ harness: HARNESS[status.status], message: status.message ?? undefined,
    tests: tests.map((t) => ({ name: t.name, status: STATUS[t.status], message: t.message ?? undefined })) });
  process.stdout.write(`\nRESULT ${line}\n`, () => process.exit(0));
});
setTimeout(() => timeout(), +limit).unref();
process.on("beforeExit", () => { if (!finished) timeout(); });   // nothing is left that could finish the tests

if (file.endsWith(".js")) {
  for (const [, src] of text.matchAll(/^\/\/\s*META:\s*script=(.+)$/gm)) load(find(src));
  load(path);
} else {
  for (const [, src, body] of text.matchAll(/<script(?:\s+src=["']?([^"'>]+)["']?)?[^>]*>([\s\S]*?)<\/script>/g))
    if (!src) runInThisContext(body, { filename: path }); else if (!/\/testharness(report)?\.js$/.test(src)) load(find(src));
}
