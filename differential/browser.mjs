import { createRequire } from "node:module";
import { createServer } from "node:http";
const pw = createRequire((process.env.PLAYWRIGHT_DIR ?? "/opt/src/browsers") + "/x.js")("playwright");
export const BROWSERS = ["chromium", "firefox", "webkit"];

// Runs in the page. Gives one trace per program, in the oracle's notation.
async function runAll({ programs, wait, name }) {
  const promise = (r) => new Promise((ok, no) => { r.onsuccess = () => ok(r.result); r.onerror = () => no(r.error); });
  const open = indexedDB.open(name);
  open.onupgradeneeded = () => { open.result.createObjectStore("0"); open.result.createObjectStore("1"); };
  let db = await promise(open);
  const pause = () => { if (wait) { const t = performance.now() + wait; while (performance.now() < t); } };
  const later = () => new Promise((r) => setTimeout(r));
  async function run(p) {
    const setup = db.transaction(["0", "1"], "readwrite");
    setup.objectStore("0").clear(); setup.objectStore("1").clear(); setup.objectStore("0").put(100, 0);
    await new Promise((r, no) => { setup.oncomplete = r; setup.onabort = () => no(setup.error); });
    const log = [], txs = [], stores = [], live = new Set(); let done; const finished = new Promise((r) => (done = r));
    const end = (t, what) => { log.push(what); live.delete(t); if (!live.size) done(); };
    const script = (instrs, event) => { for (const i of instrs) { pause(); exec(i, event); } };
    const exec = ([k, n], event) => {
      if (k === "open") {
        const names = p.txs[n].scope.map(String), tx = db.transaction(names, p.txs[n].rw ? "readwrite" : "readonly");
        txs[n] = tx; stores[n] = Object.fromEntries(names.map((s) => [s, tx.objectStore(s)])); live.add(n);
        tx.oncomplete = () => end(n, `T${n}:complete`); tx.onabort = () => end(n, `T${n}:abort:${tx.error?.name ?? "null"}`);
      } else if (k === "place") {
        const d = p.reqs[n], store = stores[d.tx]?.[d.store]; if (!store) return;
        let r; try { const [op, key, v] = d.op; r = v === undefined ? store[op](key) : store[op](v, key); }
        catch (e) { log.push(`r${n}!${e.name}`); return; }
        r.onsuccess = (e) => { log.push(`r${n}=${d.op[0] === "get" ? r.result ?? "-" : "ok"}`); script(d.onsuccess, e); };
        r.onerror = (e) => { log.push(`r${n}~${r.error.name}`); script(d.onerror, e); };
      } else if (k === "commit" || k === "abort") {
        if (txs[n]) try { txs[n][k](); } catch (e) { log.push(`${k}${n}!${e.name}`); }
      } else if (k === "prevent") event.preventDefault();
      else if (k === "throw") throw new Error("scripted");
    };
    await later(); await new Promise((r) => setTimeout(() => { r(); script(p.main); }));
    let hung = false;
    await Promise.race([finished, new Promise((r) => setTimeout(r, 2000)).then(() => (hung = live.size > 0))]);
    if (hung) { log.push(...[...live].map((t) => `T${t}:NEVER`)); db.close(); db = await promise(indexedDB.open(name)); }
    await later(); await later();
    const check = db.transaction(["0", "1"]), out = [];
    for (const s of ["0", "1"]) {
      const st = check.objectStore(s), [ks, vs] = await Promise.all([promise(st.getAllKeys()), promise(st.getAll())]);
      out.push(`S${s}{${ks.map((k, i) => `${k}:${vs[i]}`)}}`);
    }
    return [...log, ...out].join(" ");
  }
  const results = [];
  for (const p of programs) results.push(await run(p));
  db.close(); indexedDB.deleteDatabase(name);
  return results;
}
// Returns { version, traces } for each browser; `pages` tabs share the work.
export async function runInBrowsers(programs, { wait = 0, pages = 4, browsers = BROWSERS } = {}) {
  const server = createServer((_, res) => { res.setHeader("content-type", "text/html"); res.end("<!doctype html>"); }).listen(0);
  await new Promise((r) => server.once("listening", r));
  const out = Object.fromEntries(await Promise.all(browsers.map(async (b) => {
    const browser = await pw[b].launch(), traces = [];
    await Promise.all(Array.from({ length: pages }, async (_, i) => {
      const context = await browser.newContext(), page = await context.newPage();
      await page.goto(`http://localhost:${server.address().port}/`);
      const mine = programs.map((p, j) => [p, j]).filter(([, j]) => j % pages === i);
      for (let c = 0; c < mine.length; c += 50) {
        const chunk = mine.slice(c, c + 50);
        const r = await page.evaluate(runAll, { programs: chunk.map(([p]) => p), wait, name: `d${i}-${c}` });
        r.forEach((t, k) => (traces[chunk[k][1]] = t));
      }
    }));
    const version = browser.version(); await browser.close(); return [b, { version, traces }];
  })));
  server.close(); return out;
}
