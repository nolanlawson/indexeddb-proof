// When does a transaction without requests finish while another one blocks it?
import { inPages } from "../differential/pages.mjs";
const run = async ({ programs }) => { const out = [];
  for (const mode of programs) { const name = "e" + crypto.randomUUID();
    const db = await new Promise((ok) => { const r = indexedDB.open(name); r.onupgradeneeded = () => r.result.createObjectStore("s"); r.onsuccess = () => ok(r.result); });
    const log = [], a = db.transaction("s", "readwrite"), b = db.transaction("s", "readwrite"); let n = 0;
    const done = Promise.all([a, b].map((t, i) => new Promise((ok) => { t.oncomplete = () => { log.push("AB"[i] + " complete"); ok(); }; t.onabort = () => { log.push("AB"[i] + " abort"); ok(); }; })));
    const spin = () => { a.objectStore("s").put(1, 1).onsuccess = () => { if (++n < 30) return spin(); log.push("A last request");
      if (mode === "abort") { try { b.abort(); log.push("B.abort() ok"); } catch (e) { log.push("B.abort() " + e.name); } } }; }; spin();
    await done; out.push(log.join(", ")); db.close(); indexedDB.deleteDatabase(name); } return out; };
const r = await inPages(run, Array.from({ length: 40 }, (_, i) => (i % 2 ? "abort" : "watch")), 10, { pages: 2 });
for (const [b, { version, results }] of Object.entries(r)) { const c = {}; results.forEach((x) => (c[x] = (c[x] ?? 0) + 1)); console.log(b, version, c); }
