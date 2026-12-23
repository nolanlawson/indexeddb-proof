// Random data programs: one transaction, one operation at a time, compared with the Lean model.
// node data.mjs SEED COUNT [focus]
import { spawnSync } from "node:child_process";
import { mkdirSync, writeFileSync } from "node:fs";
import { rng } from "./programs.mjs"; import { inPages } from "./pages.mjs";

// ---- Keys. A number or date is written as an integer that orders like the double; see lean/Idb/Data.lean.
const buf = new DataView(new ArrayBuffer(8));
export const enc = (x) => { buf.setFloat64(0, Math.abs(x)); const n = buf.getBigUint64(0); return String(x < 0 ? -n : n); };
const NUMS = [-Infinity, -2, -0.5, 0, 0.5, 1, 1.5, 2, 3, 4, 5, 1e300, Infinity, 5e-324, 2 ** 53, 2 ** 53 - 1];
export function generator(seed, focus) {
  const rand = rng(seed), int = (n) => Math.floor(rand() * n), chance = (p) => rand() < p, pick = (a) => a[int(a.length)];
  const units = () => Array.from({ length: int(3) }, () => pick([0, 97, 98, 0xd83d, 0xde00, 0xffff, 0x7f, 0x80]));
  const key = (d = 0) => { const r = rand();
    if (r < 0.55) return ["n", enc(pick(chance(0.7) ? [0, 1, 2, 3] : NUMS))]; if (r < 0.65) return ["d", enc(pick([0, 1, -1, 2]))];
    if (r < 0.78) return ["s", units()]; if (r < 0.86) return ["b", Array.from({ length: int(3) }, () => pick([0, 1, 127, 128, 255]))];
    return d > 1 ? ["n", enc(1)] : ["a", Array.from({ length: int(3) }, () => key(d + 1))]; };
  const simple = () => ["n", enc(int(4))], k = () => (focus === "simple" || chance(0.5) ? simple() : key());
  const range = () => { if (chance(0.45)) return null; if (chance(0.3)) { const x = k(); return [x, x, false, false]; }
    const lo = chance(0.8) ? k() : null, hi = !lo || chance(0.6) ? k() : null;
    // bound() throws for lower > upper, so pick a sensible pair (and #510: equal keys with an open bound throw).
    if (lo && hi) { const c = order(lo, hi); if (c === 0) return [lo, hi, false, false]; return c < 0 ? [lo, hi, chance(0.3), chance(0.3)] : [hi, lo, chance(0.3), chance(0.3)]; }
    return [lo, hi, !!lo && chance(0.3), !!hi && chance(0.3)]; };
  const dir = () => pick(["next", "nextunique", "prev", "prevunique"]);
  let v = 0;
  // What each index's key path finds: absent, a valid key, or an array for the multiEntry ones.
  const one = (p) => (chance(p) ? ["one", k()] : ["invalid"]);
  const multi = (p) => { if (!chance(p)) return ["invalid"]; if (chance(0.3)) { const x = k(); return x[0] === "a" ? ["many", dedupe(x[1])] : ["one", x]; } return ["many", dedupe(Array.from({ length: int(4) }, k))]; };
  const iks = (s) => (s === 0 ? [one(0.8), one(0.3), multi(0.5), multi(0.2)] : [one(0.4)]);
  const store = () => (chance(0.8) ? 0 : 1), index = (s) => (chance(0.35) ? null : int(s === 0 ? 4 : 1));
  const write = () => { const s = store(); return [chance(0.6) ? "put" : "add", s, s === 1 && chance(0.6) ? null : k(), ++v, iks(s)]; };
  const read = () => { const s = store(), i = index(s); return pick([["get", s, i, range() ?? [k(), null, false, false]], ["getKey", s, i, range() ?? [k(), null, false, false]], ["count", s, i, range()],
    ["getAll", s, i, range(), chance(0.4) ? 1 + int(3) : 0, dir()], ["getAll", s, i, range(), chance(0.4) ? 1 + int(3) : 0, dir()]]); };
  if (focus === "cursor") { // Many records under few index keys, then long walks with changes in between.
    const few = () => ["n", enc(int(3))], pk = () => ["n", enc(int(8))], vals = () => [["one", few()], ["invalid"], chance(0.4) ? ["many", dedupe([few(), few()])] : ["invalid"], ["invalid"]];
    const ops = Array.from({ length: 5 + int(5) }, () => ["put", 0, pk(), ++v, vals()]);
    ops.push(["openCursor", 0, pick([null, 0, 0, 0, 2]), chance(0.7) ? null : [few(), null, chance(0.5), false], dir(), chance(0.3)]);
    for (let m = 2 + int(6); m--; ) { const c = rand(); ops.push(c < 0.4 ? ["continue", null] : c < 0.5 ? ["continue", pk()] : c < 0.65 ? ["advance", 1 + int(3)] : c < 0.72 ? ["continuePrimaryKey", few(), pk()]
      : c < 0.8 ? ["update", ++v, vals()] : c < 0.87 ? ["deleteAtCursor"] : c < 0.93 ? ["put", 0, pk(), ++v, vals()] : ["delete", 0, [pk(), null, false, false]].map((x) => (Array.isArray(x) ? [x[0], x[0], false, false] : x))); }
    return ops;
  }
  const ops = Array.from({ length: 3 + int(5) }, write);
  for (let n = 2 + int(6); n--; ) {
    if (chance(0.45)) ops.push(read());
    else {
      const s = store(), i = index(s); ops.push(["openCursor", s, i, range(), dir(), chance(0.25)]);
      for (let m = 1 + int(5); m--; ) ops.push(chance(0.5) ? ["continue", chance(0.3) ? k() : null] : pick([["advance", 1 + int(3)], ["continuePrimaryKey", k(), k()], ["update", ++v, iks(s)], ["deleteAtCursor"], ["delete", s, range()], write(), read()]));
    }
  }
  return ops;
}
// "n4611686018427387904" -> "2"; only for printing.
export const pretty = (t) => String(t).replace(/"n","(-?\d+)"|\bn(-?\d+)|\["d","(-?\d+)"\]|\bd(-?\d+)/g, (_, a, b, c, d) => { const n = BigInt(a ?? b ?? c ?? d); buf.setBigUint64(0, n < 0n ? -n : n);
  const x = (n < 0n ? -1 : 1) * buf.getFloat64(0); return c ?? d ? `date(${x})` : String(x); });
const RANK = { n: 0, d: 1, s: 2, b: 3, a: 4 };
export function order(a, b) {
  if (a[0] !== b[0]) return RANK[a[0]] - RANK[b[0]]; if (a[0] === "n" || a[0] === "d") { const x = BigInt(a[1]), y = BigInt(b[1]); return x < y ? -1 : x > y ? 1 : 0; }
  for (let i = 0; i < Math.min(a[1].length, b[1].length); i++) { const c = a[0] === "a" ? order(a[1][i], b[1][i]) : a[1][i] - b[1][i]; if (c) return c; }
  return a[1].length - b[1].length; }
const dedupe = (ks) => ks.filter((x, i) => ks.findIndex((y) => order(x, y) === 0) === i);

// ---- In the page.
async function runData({ programs, name }) {
  const P = (r) => new Promise((ok, no) => { r.onsuccess = () => ok(r.result); r.onerror = (e) => { e.preventDefault(); e.stopPropagation(); no(r.error); }; });
  const open = indexedDB.open(name);
  open.onupgradeneeded = () => { const s = open.result.createObjectStore("0"); s.createIndex("0", "i0"); s.createIndex("1", "i1", { unique: true });
    s.createIndex("2", "i2", { multiEntry: true }); s.createIndex("3", "i3", { unique: true, multiEntry: true }); };
  let db = await P(open), version = 1;
  const buf = new DataView(new ArrayBuffer(8));
  const enc = (x) => { buf.setFloat64(0, Math.abs(x)); const n = buf.getBigUint64(0); return String(x < 0 ? -n : n); };
  const dec = (t) => { const n = BigInt(t); buf.setBigUint64(0, n < 0n ? -n : n); const x = buf.getFloat64(0); return n < 0n ? -x : x; };
  const js = ([t, v]) => t === "n" ? dec(v) : t === "d" ? new Date(dec(v)) : t === "s" ? String.fromCharCode(...v) : t === "b" ? new Uint8Array(v).buffer : v.map(js);
  const show = (k) => typeof k === "number" ? "n" + enc(k) : k instanceof Date ? "d" + enc(+k) : typeof k === "string" ? "s" + Array.from({ length: k.length }, (_, i) => k.charCodeAt(i)).join(".")
    : k instanceof ArrayBuffer ? "b" + [...new Uint8Array(k)].join(".") : `[${k.map(show)}]`;
  const range = (r) => { if (!r) return null; const [l, u, lo, uo] = r; return l && u ? IDBKeyRange.bound(js(l), js(u), lo, uo) : l ? IDBKeyRange.lowerBound(js(l), lo) : IDBKeyRange.upperBound(js(u), uo); };
  const value = (v, iks) => { const o = { v }; iks.forEach((ik, i) => { if (ik[0] === "one") o["i" + i] = js(ik[1]); else if (ik[0] === "many") o["i" + i] = ik[1].map(js); }); return o; };
  const bulk = typeof IDBObjectStore.prototype.getAllRecords === "function";
  const out = [];
  for (const ops of programs) {
    // A fresh store 1, so that its key generator starts at 1.
    db.close(); const up = indexedDB.open(name, ++version);
    up.onupgradeneeded = () => { const d = up.result, t = up.transaction; if (d.objectStoreNames.contains("1")) d.deleteObjectStore("1");
      d.createObjectStore("1", { autoIncrement: true }).createIndex("0", "i0", { unique: true }); t.objectStore("0").clear(); };
    db = await P(up);
    const tx = db.transaction(["0", "1"], "readwrite"), log = []; let cur = null, req = null, last = 0;
    const src = (s, i) => { const st = tx.objectStore(String(s)); return i === null ? st : st.index(String(i)); };
    const rec = (c, primary, v) => `${show(c.key)}/${show(primary)}/${v}`;
    for (const op of ops) {
      const [kind, ...a] = op; let r;
      try {
        if (kind === "put" || kind === "add") { const v = value(a[2], a[3]), st = tx.objectStore(String(a[0])); r = show(await P(a[1] ? st[kind](v, js(a[1])) : st[kind](v))); }
        else if (kind === "delete") { await P(tx.objectStore(String(a[0])).delete(range(a[1]) ?? IDBKeyRange.lowerBound(-Infinity))); r = "done"; }
        else if (kind === "clear") { await P(tx.objectStore(String(a[0])).clear()); r = "done"; }
        else if (kind === "get") { const v = await P(src(a[0], a[1]).get(range(a[2]))); r = v ? "v" + v.v : "-"; }
        else if (kind === "getKey") { const k = await P(src(a[0], a[1]).getKey(range(a[2]))); r = k === undefined ? "-" : show(k); }
        else if (kind === "count") r = "#" + (await P(a[2] ? src(a[0], a[1]).count(range(a[2])) : src(a[0], a[1]).count()));
        else if (kind === "getAll") {
          if (bulk) { const o = { direction: a[4] }; if (a[2]) o.query = range(a[2]); if (a[3]) o.count = a[3];
            const recs = await P(src(a[0], a[1]).getAllRecords(o)); r = recs.map((x) => rec(x, x.primaryKey, x.value.v)).join(" ");
            const vs = await P(src(a[0], a[1]).getAll(o)), ks = await P(src(a[0], a[1]).getAllKeys(o));
            if (vs.map((v) => v.v).join() !== recs.map((x) => x.value.v).join()) r += " | getAll differs: " + vs.map((v) => v.v);
            if (ks.map(show).join() !== recs.map((x) => show(x.primaryKey)).join()) r += " | getAllKeys differs: " + ks.map(show); }
          else r = "unsupported";
        } else if (kind === "openCursor") { const s = src(a[0], a[1]); req = a[4] ? s.openKeyCursor(range(a[2]), a[3]) : s.openCursor(range(a[2]), a[3]); req.keyOnly = a[4]; const c = await P(req); cur = c ?? null; r = c ? "cursor" : "-"; if (!c) req = null; }
        else if (!cur) r = "skipped";
        else if (kind === "continue") { a[0] ? cur.continue(js(a[0])) : cur.continue(); r = (await P(req)) ? "cursor" : "-"; }
        else if (kind === "continuePrimaryKey") { cur.continuePrimaryKey(js(a[0]), js(a[1])); r = (await P(req)) ? "cursor" : "-"; }
        else if (kind === "advance") { cur.advance(a[0]); r = (await P(req)) ? "cursor" : "-"; }
        else if (kind === "update") { r = show(await P(cur.update(value(a[0], a[1])))); }
        else if (kind === "deleteAtCursor") { await P(cur.delete()); r = "done"; }
        if (r === "cursor") r = rec(cur, cur.primaryKey, req.keyOnly ? "key" : cur.value.v);
      } catch (e) { r = (e.stack && false) || `!${e.name}`; }
      log.push(r);
    }
    await new Promise((r) => { tx.oncomplete = tx.onabort = r; try { tx.commit(); } catch { r(); } });
    out.push(log);
  }
  db.close(); indexedDB.deleteDatabase(name); return out;
}
// The browser can't tell a synchronous exception from a failed request once it's awaited, and a key cursor has no value.
const norm = (lean, seen) => { const l = lean.replace("~", "!"); return seen.endsWith("/key") ? l.replace(/\/\d+$/, "/key") : l; };
export function model(programs) {
  const r = spawnSync(new URL("../lean/.lake/build/bin/dataOracle", import.meta.url).pathname, { input: programs.map((p) => JSON.stringify(p)).join("\n"), maxBuffer: 2 ** 31 });
  if (r.status !== 0) throw new Error(String(r.stderr)); return r.stdout.toString().trim().split("\n").map(JSON.parse);
}
export const compare = (lean, seen) => seen.findIndex((s, i) => s !== "unsupported" && norm(lean[i], s) !== s);
if (process.argv[1].endsWith("/data.mjs")) {
  const [seed, count, focus] = process.argv.slice(2);
  const programs = Array.from({ length: +count }, (_, i) => generator(+seed + i, focus)), lean = model(programs), t = Date.now();
  const runs = await inPages(runData, programs, 25), bad = [];
  console.log(`${count} programs, ${programs.flat().length} operations, ${Date.now() - t} ms${focus ? `, ${focus} keys` : ""}`);
  for (const [b, r] of Object.entries(runs)) {
    let n = 0, un = 0;
    r.results.forEach((seen, i) => { un += seen.filter((s) => s === "unsupported").length; const at = compare(lean[i], seen); if (at >= 0) { n++; bad.push({ b, seed: +seed + i, at, ops: programs[i].slice(0, at + 1), lean: lean[i].slice(0, at + 1), seen: seen.slice(0, at + 1) }); } });
    console.log(`  ${b} ${r.version}: ${n} programs differ${un ? `; ${un} operations unsupported` : ""}`);
  }
  // Shrink: drop one operation at a time for as long as that browser still differs on the last one.
  const kindOf = (x) => `${x.b} ${x.ops.at(-1)[0]}`, shrunk = new Map();
  for (const x of bad.sort((x, y) => x.ops.length - y.ops.length)) if ((shrunk.get(kindOf(x)) ?? []).length < 4) shrunk.set(kindOf(x), [...(shrunk.get(kindOf(x)) ?? []), x]);
  await Promise.all([...shrunk.values()].flat().map(async (x) => {
    for (let changed = true; changed; ) {
      changed = false;
      const tries = x.ops.slice(0, -1).map((_, i) => x.ops.filter((_, j) => j !== i)); if (!tries.length) break;
      const l = model(tries), r = (await inPages(runData, tries, 25, { pages: 1, browsers: [x.b] }))[x.b].results;
      const hit = tries.findIndex((t, i) => compare(l[i], r[i]) === t.length - 1);
      if (hit >= 0) { x.ops = tries[hit]; x.lean = l[hit]; x.seen = r[hit]; x.at = x.ops.length - 1; changed = true; }
    }
  }));
  bad.sort((x, y) => JSON.stringify(x.ops).length - JSON.stringify(y.ops).length);
  mkdirSync(new URL("results", import.meta.url), { recursive: true }); writeFileSync(new URL(`results/data-${seed}${focus ? "-" + focus : ""}.json`, import.meta.url), JSON.stringify(bad));
  const by = new Map(); for (const x of bad) { const k = `${x.b} ${x.ops[x.at][0]}`; by.set(k, [...(by.get(k) ?? []), x]); }
  for (const [k, xs] of by) { console.log(`\n## ${k}: ${xs.length}`); for (const x of xs.slice(0, 3)) { console.log(`  [${x.seed}]`); x.ops.forEach((o, i) => console.log(`    ${pretty(JSON.stringify(o))}  ->  ${pretty(x.lean[i])}${i === x.at ? `   SEEN ${pretty(x.seen[i])}` : ""}`)); } }
}
