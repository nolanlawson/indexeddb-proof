// Plain JavaScript reproductions, one per finding, with no Lean and no harness.
// node repros.mjs   (PROFILE=disk for a normal on-disk profile)
import { inPages } from "../differential/pages.mjs";
const run = async ({ programs: tests }) => {
  const out = [];
  for (const src of tests) {
    const name = "repro-" + crypto.randomUUID();
    const db = await new Promise((ok, no) => { const r = indexedDB.open(name); r.onerror = () => no(r.error);
      r.onupgradeneeded = () => { r.result.createObjectStore("s", { keyPath: "id" }).createIndex("k", "k"); }; r.onsuccess = () => ok(r.result); });
    const seed = (rows) => new Promise((ok) => { const t = db.transaction("s", "readwrite"); for (const [id, k] of rows) t.objectStore("s").put({ id, k }); t.oncomplete = ok; });
    try { out.push(await Promise.race([(0, eval)(`(${src})`)(db, seed), new Promise((r) => setTimeout(r, 4000, "timed out"))])); } catch (e) { out.push(String(e)); }
    db.close(); indexedDB.deleteDatabase(name);
  }
  return out;
};
const ids = (db) => new Promise((ok) => { const r = db.transaction("s").objectStore("s").getAllKeys(); r.onsuccess = () => ok(r.result.join()); });
const ending = (t) => new Promise((ok) => { t.oncomplete = () => ok("complete"); t.onabort = () => ok("abort, error " + (t.error?.name ?? null)); });
const helpers = `const ids=${ids}, ending=${ending};`;
export const REPROS = {
  "Firefox: failed add(), then commit(), still commits": ["abort, error ConstraintError; stored 1", async (db, seed) => {
    await seed([[1, 0]]); const t = db.transaction("s", "readwrite"), s = t.objectStore("s"), end = ending(t);
    s.put({ id: 2, k: 0 }); s.add({ id: 1, k: 9 }); s.put({ id: 3, k: 0 }); t.commit(); return (await end) + "; stored " + (await ids(db)); }],
  "Firefox: advance(n) on nextunique counts duplicates": ["1/1 3/4", async (db, seed) => {
    await seed([[1, 1], [2, 2], [3, 2], [4, 3]]); const seen = [];
    return new Promise((ok) => { db.transaction("s").objectStore("s").index("k").openCursor(null, "nextunique").onsuccess = (e) => { const c = e.target.result; if (!c) return ok(seen.join(" ")); seen.push(c.key + "/" + c.primaryKey); c.advance(2); }; }); }],
  "WebKit: index cursor returns records again after one put()": ["1/1 1/2 2/3 3/4 4/5", async (db, seed) => {
    await seed([[1, 1], [2, 1], [3, 2], [4, 3], [5, 4]]); const seen = []; let first = true;
    return new Promise((ok) => { const s = db.transaction("s", "readwrite").objectStore("s"); s.index("k").openCursor().onsuccess = (e) => { const c = e.target.result; if (!c || seen.length > 30) return ok(seen.join(" ")); seen.push(c.key + "/" + c.primaryKey);
      if (first) { first = false; c.update({ id: 1, k: 1, touched: true }); } c.continue(); }; }); }],
  "WebKit: onerror calling commit() aborts": ["complete; stored 1,2", async (db, seed) => {
    await seed([[1, 0]]); const t = db.transaction("s", "readwrite"), s = t.objectStore("s"), end = ending(t); s.put({ id: 2, k: 0 }); s.add({ id: 1, k: 9 }).onerror = () => t.commit(); return (await end) + "; stored " + (await ids(db)); }],
  "Chromium: UnknownError after a handled failure during commit()": ["abort, error ConstraintError; stored 1", async (db, seed) => {
    await seed([[1, 0]]); const t = db.transaction("s", "readwrite"), end = ending(t); t.objectStore("s").add({ id: 1, k: 9 }).onerror = (e) => e.preventDefault(); t.commit(); return (await end) + "; stored " + (await ids(db)); }],
  "Chromium: error is set after abort() in onerror": ["abort, error null; stored 1", async (db, seed) => {
    await seed([[1, 0]]); const t = db.transaction("s", "readwrite"), end = ending(t); t.objectStore("s").add({ id: 1, k: 9 }).onerror = () => t.abort(); return (await end) + "; stored " + (await ids(db)); }],
};
if (process.argv[1]?.endsWith("repros.mjs")) {
  const names = Object.keys(REPROS), src = names.map((n) => `(db, seed) => { ${helpers} return (${REPROS[n][1]})(db, seed); }`);
  const rounds = 10, all = await inPages(run, Array.from({ length: rounds }, () => src).flat(), src.length, { pages: 4 });
  names.forEach((n, i) => { console.log(`\n${n}\n  expected  ${REPROS[n][0]}`);
    for (const [b, r] of Object.entries(all)) { const got = {}; for (let k = 0; k < rounds; k++) { const v = r.results[k * names.length + i]; got[v] = (got[v] ?? 0) + 1; } console.log(`  ${b.padEnd(9)} ${r.version}: ` + Object.entries(got).map(([v, c]) => `${v === REPROS[n][0] ? "ok  " : "BAD "}${v}  (${c}/${rounds})`).join(" | ")); } });
}
