// node unhandled.mjs   What the browsers do when commit() is called in the handler of an error nobody has handled (yet),
// and whether aborting a transaction that never started disturbs a key generator. 20 runs of each.
import { inPages } from "./pages.mjs";
async function run({ programs, name }) {
  const out = [];
  for (const [n, p] of programs.entries()) {
    const open = indexedDB.open(name + "-" + n + "-" + Math.random());
    open.onupgradeneeded = () => { open.result.createObjectStore("s").put("old", 1); open.result.createObjectStore("g", { autoIncrement: true }); };
    const db = await new Promise((r, no) => { open.onsuccess = () => r(open.result); open.onerror = no; });
    const log = [];
    const ended = (tx, t = "") => new Promise((r) => { tx.oncomplete = () => { log.push(t + "complete"); r(); }; tx.onabort = () => { log.push(t + "abort:" + (tx.error?.name ?? null)); r(); }; });
    if (p === "generator") {
      const a = db.transaction("g", "readwrite"), b = db.transaction("g", "readwrite"), done = [ended(a, "a:"), ended(b, "b:")];
      const g = a.objectStore("g"); g.put("one").onsuccess = () => { try { b.abort(); } catch (e) { log.push(e.name); } g.put("two"); };
      await Promise.all(done);
      const c = db.transaction("g", "readwrite"); c.objectStore("g").put("three"); await ended(c, "c:");
    } else {
      const tx = db.transaction("s", "readwrite"), s = tx.objectStore("s"), done = ended(tx);
      s.put("new", 2);
      s.add("dup", 1).onerror = (e) => { for (const step of p.split(" ")) { if (step === "prevent") e.preventDefault(); if (step === "commit") tx.commit(); if (step === "throw") { window.onerror = () => true; throw new Error("scripted"); } } };
      if (p.endsWith("pending")) s.put("later", 3).onsuccess = () => log.push("later:ok");
      await done;
    }
    const tx = db.transaction(["s", "g"]); const keys = await Promise.all(["s", "g"].map((x) => new Promise((r) => { const q = tx.objectStore(x).getAllKeys(); q.onsuccess = () => r(q.result); })));
    out.push(log.join(" ") + "  keys " + (p === "generator" ? keys[1] : keys[0])); db.close();
  }
  return out;
}
const cases = ["nothing", "prevent", "commit", "prevent commit", "commit prevent", "commit throw", "prevent commit throw", "commit pending", "prevent commit pending", "generator"];
const programs = Array.from({ length: 20 }, () => cases).flat();
for (const [b, { version, results }] of Object.entries(await inPages(run, programs, 50, { pages: 2 }))) {
  console.log(b, version);
  cases.forEach((c, i) => { const n = {}; results.forEach((r, j) => { if (j % cases.length === i) n[r] = (n[r] ?? 0) + 1; }); console.log("  " + c.padEnd(24), Object.entries(n).map(([k, v]) => `${v}x ${k}`).join(" | ")); });
}
