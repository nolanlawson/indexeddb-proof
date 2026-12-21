// abort() in the task that created the transaction. Read literally, cleanup then sets the finished transaction back to inactive,
// so a second abort() works and fires a second abort event. node revived.mjs
import { inPages } from "../differential/pages.mjs";
const run = async ({ programs }) => { const out = [];
  for (const withRequest of programs) { const name = "r" + crypto.randomUUID();
    const db = await new Promise((ok) => { const r = indexedDB.open(name); r.onupgradeneeded = () => r.result.createObjectStore("s"); r.onsuccess = () => ok(r.result); });
    const log = [], a = db.transaction("s", "readwrite"); a.onabort = () => log.push("A abort"); a.oncomplete = () => log.push("A complete");
    if (withRequest) a.objectStore("s").put(1, 1); a.abort();
    const b = db.transaction("s", "readwrite"); b.oncomplete = () => log.push("B complete"); b.onabort = () => log.push("B abort");
    b.objectStore("s").put(2, 2).onsuccess = () => { try { a.abort(); log.push("second A.abort() accepted"); } catch (e) { log.push("second A.abort() " + e.name); } };
    await new Promise((r) => setTimeout(r, 150)); out.push(log.join(", ")); db.close(); indexedDB.deleteDatabase(name); } return out; };
for (const [b, { version, results }] of Object.entries(await inPages(run, Array.from({ length: 40 }, (_, i) => i % 2 === 1), 10, { pages: 2 }))) { const c = {}; results.forEach((x) => (c[x] = (c[x] ?? 0) + 1)); console.log(b, version, c); }
