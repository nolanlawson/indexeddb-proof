// Small programs for questions that WPT doesn't settle, run on this engine and in three browsers: node probes.mjs
import { inPages } from "../differential/pages.mjs";
import * as lib from "./lib/index.mjs";
async function probe({ programs, name }) {
  const { indexedDB, IDBKeyRange } = globalThis.engineUnderTest ?? globalThis;
  const end = (r) => new Promise((ok) => { r.onsuccess = () => ok(r.result); r.onerror = (e) => { e.preventDefault(); ok(r.error); }; });
  const out = {};
  { // The upgrade that creates a database is aborted; what does open() without a version find?
    const n = `${name}-zero`, a = indexedDB.open(n, 5); a.onupgradeneeded = () => a.transaction.abort(); await end(a);
    const b = indexedDB.open(n); let upgraded = false; b.onupgradeneeded = () => (upgraded = true); const db = await end(b);
    out["open() after an aborted creation"] = `version ${db.version}, upgradeneeded ${upgraded}`; db.close?.(); await end(indexedDB.deleteDatabase(n));
  }
  { // "Convert a value to a key" never takes an array out of `seen`, so the same array twice in one key is invalid.
    const x = [1]; try { indexedDB.cmp([x, x], [x, x]); out["key [x, x]"] = "valid"; } catch (e) { out["key [x, x]"] = e.name; }
  }
  { // The value's getter aborts the transaction while put() clones it.
    const n = `${name}-clone`, a = indexedDB.open(n, 1); a.onupgradeneeded = () => a.result.createObjectStore("s"); const db = await end(a);
    const tx = db.transaction("s", "readwrite"), log = []; tx.onabort = () => log.push("abort"); tx.oncomplete = () => log.push("complete");
    try { const r = tx.objectStore("s").put({ get x() { tx.abort(); return 1; } }, 1); r.onsuccess = () => log.push("success"); r.onerror = () => log.push(r.error.name); log.push("request"); } catch (e) { log.push(`throws ${e.name}`); }
    await new Promise((r) => setTimeout(r, 200)); out["getter aborts during put()"] = log.join(", "); db.close(); await end(indexedDB.deleteDatabase(n));
  }
  { // An old, closed connection changes the schema during another connection's upgrade.
    const n = `${name}-old`, old = await end(indexedDB.open(n, 1)); old.close();
    const b = indexedDB.open(n, 2); b.onupgradeneeded = () => { try { old.createObjectStore("s"); out["createObjectStore() on an old connection"] = "allowed"; } catch (e) { out["createObjectStore() on an old connection"] = e.name; } };
    (await end(b)).close(); await end(indexedDB.deleteDatabase(n));
  }
  return programs.map(() => out);
}
globalThis.engineUnderTest = lib;
const all = { lean: (await probe({ programs: [0], name: "p" }))[0] };
lib.setReadings({ dropNew: false }); all["lean, dropNew=false"] = (await probe({ programs: [0], name: "q" }))[0];
for (const [b, r] of Object.entries(await inPages(probe, [0], 1, { pages: 1 }))) all[`${b} ${r.version}`] = r.results[0];
for (const [k, v] of Object.entries(all)) console.log(k, v);
