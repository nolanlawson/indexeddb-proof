// Real browsers on: a success handler that runs `store.add(duplicate); [busy-wait]; tx.commit()`.
// The spec's description of commit() says a failed request aborts the transaction.
// Its algorithms allow either outcome. Usage: node commit-race.mjs (needs playwright, see PLAYWRIGHT_DIR)
import { createRequire } from "node:module";
import { createServer } from "node:http";
const require = createRequire((process.env.PLAYWRIGHT_DIR ?? "/opt/src/browsers") + "/x.js");
const pw = require("playwright");
const RUNS = 30;

const inPage = async ({ RUNS }) => {
  const once = (mode, wait) => new Promise((resolve, reject) => {
    const name = "race" + Math.random(), open = indexedDB.open(name);
    open.onerror = () => reject(open.error);
    open.onupgradeneeded = () => open.result.createObjectStore("s").put("old", "k");
    open.onsuccess = () => {
      const db = open.result, tx = db.transaction("s", "readwrite"), s = tx.objectStore("s"), log = [];
      const done = (what) => {
        const check = db.transaction("s").objectStore("s").get("k2");
        check.onsuccess = () => { db.close(); indexedDB.deleteDatabase(name);
          resolve(`${what}, first write ${check.result ? "kept" : "lost"}, ${log.join("+") || "no error event"}`); };
      };
      tx.oncomplete = () => done("complete"); tx.onabort = () => done("abort");
      const body = () => {
        const r = s.add("dup", "k");
        r.onerror = (e) => { log.push("error event"); if (mode.startsWith("onerror: commit()")) tx.commit();
          if (mode.endsWith("preventDefault")) e.preventDefault(); };
        const until = performance.now() + wait; while (performance.now() < until);
        if (!mode.startsWith("control: no commit()") && !mode.startsWith("onerror")) tx.commit();
      };
      const put = s.put("new", "k2");
      // The first control is what WPT tests: everything in the task that created the transaction.
      if (mode === "control: creating task") body(); else put.onsuccess = body;
    };
  });
  const out = {};
  for (const mode of ["commit()", "commit(), preventDefault", "onerror: commit()", "onerror: commit(), preventDefault", "control: creating task", "control: no commit()", "control: no commit(), preventDefault"]) for (const wait of [0, 50]) {
    const n = {};
    for (let i = 0; i < RUNS; i++) { const r = await once(mode, wait); n[r] = (n[r] ?? 0) + 1; }
    out[`${mode}, wait ${wait} ms`] = n;
  }
  return out;
};
const server = createServer((_, res) => { res.setHeader("content-type", "text/html"); res.end("<!doctype html>"); }).listen(0);
await new Promise((r) => server.once("listening", r));
const results = await Promise.all(["chromium", "firefox", "webkit"].map(async (b) => {
  try {
    const browser = await pw[b].launch(), page = await browser.newPage();
    await page.goto(`http://localhost:${server.address().port}/`);
    const r = await page.evaluate(inPage, { RUNS }), v = browser.version(); await browser.close();
    return [`${b} ${v}`, r];
  } catch (e) { return [b, String(e).slice(0, 600)]; }
}));
for (const [b, r] of results) {
  console.log(`\n${b}`);
  if (typeof r === "string") console.log(r);
  else for (const [k, n] of Object.entries(r)) console.log(`  ${k.padEnd(52)} ${Object.entries(n).map(([o, c]) => `${c}x ${o}`).join(" | ")}`);
}
server.close();
