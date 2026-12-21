// A rough speed measurement: node bench.mjs [fake]
const fake = process.argv[2] === "fake";
const { indexedDB } = fake ? (await import("/opt/src/fakeIndexedDB/build/esm/index.js")) && { indexedDB: (await import("/opt/src/fakeIndexedDB/build/esm/fakeIndexedDB.js")).default } : await import("./lib/index.mjs");
const end = (r) => new Promise((ok, no) => { r.onsuccess = () => ok(r.result); r.onerror = () => no(r.error); });
const done = (t) => new Promise((ok, no) => { t.oncomplete = ok; t.onabort = () => no(t.error); });
if (!fake) { const { createRequire } = await import("node:module"), { call } = createRequire(import.meta.url)("./build/idb.node");
  const k = (x) => { const b = Buffer.alloc(9); b.writeDoubleBE(x, 1); return b; }, m = Buffer.concat([Buffer.from([34]), k(1), k(2)]), t = process.hrtime.bigint();
  for (let i = 0; i < 1e6; i++) call(m); console.log(`one call to Lean (compare two keys): ${Number(process.hrtime.bigint() - t) / 1e6 | 0} ns`); }
for (const n of [100, 1000, 5000]) {
  const open = indexedDB.open(`bench${n}`, 1); open.onupgradeneeded = () => open.result.createObjectStore("s", { keyPath: "id" }).createIndex("i", "x");
  const db = await end(open), time = async (what, f) => { const t = performance.now(); await f(); const ms = performance.now() - t; console.log(`${n} ${what}: ${ms.toFixed(0)} ms, ${(ms / n * 1000).toFixed(0)} us each`); };
  await time("puts in one transaction, one index", async () => { const t = db.transaction("s", "readwrite"), s = t.objectStore("s"); for (let i = 0; i < n; i++) s.put({ id: i, x: (i * 7919) % n }); await done(t); });
  await time("gets in one transaction", async () => { const t = db.transaction("s"), s = t.objectStore("s"); for (let i = 0; i < n; i++) s.get(i); await done(t); });
  if (n <= 1000) await time("records through an index cursor", async () => { const t = db.transaction("s"), r = t.objectStore("s").index("i").openCursor(); r.onsuccess = () => r.result?.continue(); await done(t); });
  await time("records in one getAll()", async () => { await end(db.transaction("s").objectStore("s").getAll()); });
  db.close();
}
