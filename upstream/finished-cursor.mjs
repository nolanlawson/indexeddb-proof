import { start } from "../differential/pages.mjs";
import { createServer } from "node:http";
async function test() {
  const P = (r) => new Promise((ok, no) => { r.onsuccess = () => ok(r.result); r.onerror = () => no(r.error); });
  const o = indexedDB.open("pk" + Math.random());
  o.onupgradeneeded = () => { const s = o.result.createObjectStore("s"); s.createIndex("i", ""); };
  const db = await P(o), out = {};
  const t = db.transaction("s", "readwrite"), s = t.objectStore("s");
  for (const n of [1, 2, 3]) s.put(n * 10, n);
  const rd = (c, k) => { try { return String(c[k]); } catch (e) { return "throws " + e.name; } };
  for (const [nm, src] of [["store", s], ["index", s.index("i")]])
    for (const how of ["advance", "continue"]) {
      const r = src.openCursor(); let c = await P(r); const keep = c;
      if (how === "advance") { c.advance(3); c = await P(r); }
      else for (let i = 0; i < 3; i++) { c.continue(); c = await P(r); }
      out[nm + " " + how] = `result=${c} key=${rd(keep, "key")} primaryKey=${rd(keep, "primaryKey")} value=${rd(keep, "value")}`;
    }
  return out;
}
const server = createServer((_, res) => { res.setHeader("content-type", "text/html"); res.end("<!doctype html>"); }).listen(0);
await new Promise((r) => server.once("listening", r));
for (const b of ["chromium", "firefox", "webkit"]) {
  const br = await start(b); 
  try { const p = await br.page(`http://localhost:${server.address().port}/`); 
    await p.goto?.(`http://localhost:${server.address().port}/`);
    console.log(b, br.version, JSON.stringify(await p.evaluate(test), null, 1)); } catch (e) { console.log(b, e); }
  await br.close?.();
}
process.exit(0);
