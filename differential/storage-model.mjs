// The model: what the spec says the whole database looks like after each step. Plain JavaScript, not Lean.
import "./storage-shared.js"; import { rng } from "./programs.mjs"; const { S } = globalThis;
const rank = (k) => typeof k === "number" ? 0 : k instanceof Date ? 1 : typeof k === "string" ? 2 : Array.isArray(k) ? 4 : 3;
export function cmp(a, b) { const r = rank(a) - rank(b); if (r) return r; if (rank(a) === 0) return a - b || 0; if (rank(a) === 1) return +a - +b; if (rank(a) === 2) return a < b ? -1 : a > b ? 1 : 0;
  const [x, y] = rank(a) === 3 ? [new Uint8Array(a), new Uint8Array(b)] : [a, b]; for (let i = 0; i < Math.min(x.length, y.length); i++) { const c = rank(a) === 3 ? x[i] - y[i] : cmp(x[i], y[i]); if (c) return c; } return x.length - y.length; }
// "Convert a value to a key": gives undefined if it isn't one. A typed array is a valid key; an array with a hole is not.
export const toKey = (k, seen = []) => { if (typeof k === "number") return isNaN(k) ? undefined : k; if (typeof k === "string") return k; if (k instanceof Date) return isNaN(+k) ? undefined : k; if (k instanceof ArrayBuffer) return k; if (ArrayBuffer.isView(k)) return k.buffer.slice(k.byteOffset, k.byteOffset + k.byteLength);
  if (!Array.isArray(k) || seen.includes(k)) return undefined; const o = []; for (let i = 0; i < k.length; i++) { const x = Object.hasOwn(k, i) ? toKey(k[i], [...seen, k]) : undefined; if (x === undefined) return undefined; o.push(x); } return o; };
const at = (v, path) => { if (Array.isArray(path)) { const r = path.map((p) => toKey(v?.[p])); return r.includes(undefined) ? undefined : r; } return v?.[path]; };
const inR = (r) => { if (r === null) return () => true; if (r.length === 1) { const k = S.key(r[0]); return (x) => cmp(x, k) === 0; } const l = S.key(r[0]), u = S.key(r[1]); return (x) => (r[2] ? cmp(x, l) > 0 : cmp(x, l) >= 0) && (r[3] ? cmp(x, u) < 0 : cmp(x, u) <= 0); };
class Fail extends Error { constructor(n) { super(n); this.n = n; } }
const MAX = 2 ** 53;
export class Model {
  constructor() { this.v = 1; this.stores = new Map(); this.held = []; }
  snap() { return { v: this.v, stores: new Map([...this.stores].map(([n, s]) => [n, { ...s, recs: [...s.recs], ix: new Map([...s.ix].map(([k, i]) => [k, { ...i }])) }])) }; }
  back(s) { this.v = s.v; this.stores = s.stores; }
  keys(ix, v) { const k = at(v, ix.path); if (ix.multi && Array.isArray(k)) return Array.from(k, (x) => toKey(x)).filter((x) => x !== undefined).filter((x, i, l) => l.findIndex((y) => cmp(x, y) === 0) === i); const c = toKey(k); return c === undefined ? [] : [c]; }
  entries(s, ix) { return s.recs.flatMap(([pk, v]) => this.keys(ix, v).map((k) => [k, pk, v])).sort((a, b) => cmp(a[0], b[0]) || cmp(a[1], b[1])); }
  store(s, key, v, noOverwrite) { const gen = s.gen; try { return this.store1(s, key, v, noOverwrite); } catch (e) { s.gen = gen; throw e; } } // A failed operation puts the key generator back.
  store1(s, key, v, noOverwrite) {
    if (s.path !== null) { const k = at(v, s.path); key = k === undefined ? undefined : toKey(k); if (k !== undefined && key === undefined) throw new Fail("DataError"); }
    if (key === undefined) { if (!s.auto) throw new Fail("DataError"); if (s.gen > MAX) throw new Fail("ConstraintError"); key = s.gen; s.gen = key >= MAX ? MAX + 2 : key + 1; if (s.path !== null) v[s.path] = key; }
    else if (s.auto && typeof key === "number" && Math.floor(Math.min(key, MAX)) >= s.gen) s.gen = key >= MAX ? MAX + 2 : Math.floor(key) + 1; // MAX + 1 isn't a double.
    const old = s.recs.findIndex(([k]) => cmp(k, key) === 0); if (old >= 0 && noOverwrite) throw new Fail("ConstraintError");
    const rest = s.recs.filter((_, i) => i !== old), tmp = { ...s, recs: rest };
    for (const ix of s.ix.values()) if (ix.unique) { const have = this.entries(tmp, ix); for (const k of this.keys(ix, v)) if (have.some(([h]) => cmp(h, k) === 0)) throw new Fail("ConstraintError"); }
    rest.push([key, v]); rest.sort((a, b) => cmp(a[0], b[0])); s.recs = rest; return key;
  }
  async op(step, op) {
    const [k, sn, ...a] = op, s = this.stores.get(sn), up = step.k === "up";
    if (k === "createStore") { if (s) throw new Fail("ConstraintError"); this.stores.set(sn, { path: a[0].keyPath, auto: a[0].autoIncrement, gen: 1, recs: [], ix: new Map() }); return "ok"; }
    if (!s || (!up && !step.stores.includes(sn))) throw new Fail("NotFoundError");
    if (k === "deleteStore") { this.stores.delete(sn); return "ok"; }
    if (k === "createIndex") { if (s.ix.has(a[0])) throw new Fail("ConstraintError"); const ix = { path: a[1], unique: a[2].unique, multi: a[2].multiEntry }; const e = this.entries(s, ix); s.ix.set(a[0], ix); if (ix.unique && e.some((x, i) => i && cmp(x[0], e[i - 1][0]) === 0)) this.doomed = true; return "ok"; }
    if (k === "deleteIndex") { if (!s.ix.delete(a[0])) throw new Fail("NotFoundError"); return "ok"; }
    if (k === "renameStore") { if (a[0] === sn) return "ok"; if (this.stores.has(a[0])) throw new Fail("ConstraintError"); this.stores.delete(sn); this.stores.set(a[0], s); return "ok"; }
    if (k === "renameIndex") { const i = s.ix.get(a[0]); if (!i) throw new Fail("NotFoundError"); if (a[1] === a[0]) return "ok"; if (s.ix.has(a[1])) throw new Fail("ConstraintError"); s.ix.delete(a[0]); s.ix.set(a[1], i); return "ok"; }
    const src = (i, r) => { if (i !== null && !s.ix.has(i)) throw new Fail("NotFoundError"); const e = i === null ? s.recs.map(([p, v]) => [p, p, v]) : this.entries(s, s.ix.get(i)), f = inR(r); return e.filter((x) => f(x[0])); };
    if (k === "put" || k === "add" || k === "putHeld") { const v = S.value(a[1]); if (k === "putHeld") { let x = this.held[a[2]]; if (a[3] && x instanceof Blob) x = x.slice(1, x.size >> 1, "s/l"); v.big = x; }
      if (s.path !== null && a[0] !== null) throw new Fail("DataError"); if (s.path === null && a[0] === null && !s.auto) throw new Fail("DataError"); return S.showKey(this.store(s, a[0] === null ? undefined : S.key(a[0]), v, k === "add")); }
    if (k === "get") return S.show(src(a[0], a[1])[0]?.[2]); if (k === "getKey") return S.showKey(src(a[0], a[1])[0]?.[1]); if (k === "count") return String(src(a[0], a[1]).length);
    if (k === "delete") { const f = inR(a[0]); s.recs = s.recs.filter(([p]) => !f(p)); return "undefined"; } if (k === "clear") { s.recs = []; return "undefined"; }
    if (k === "getAll") return S.show(src(a[0], a[1]).slice(0, a[2] || undefined).map((e) => e[2])); if (k === "getAllKeys") return src(a[0], a[1]).slice(0, a[2] || undefined).map((e) => S.showKey(e[1])).join();
    if (k === "copy") { const r = src(null, [a[0]])[0]; if (!r) return "none"; const v = { ...r[2] }; if (s.path !== null && a[1] !== null) throw new Fail("DataError"); if (s.path === null && a[1] === null && !s.auto) throw new Fail("DataError"); return S.showKey(this.store(s, a[1] === null ? undefined : S.key(a[1]), v, false)); }
    if (k === "hold") { this.held.push(src(null, [a[0]])[0]?.[2].big); return "held"; }
    if (k === "walk") { const l = src(null, null); if (a[0] === "prev") l.reverse(); const seen = []; let i = 0; for (const [p, , v] of l) { seen.push(S.showKey(p) + "=" + (await S.show(v))); if (a[1] && i++ % 2 === 0) { const j = s.recs.findIndex(([q]) => cmp(p, q) === 0); if (a[1] === "delete") s.recs = s.recs.filter((_, x) => x !== j); else s.recs = s.recs.map((r, x) => (x === j ? [p, { ...v, big: S.big(["text", a[1] === "grow" ? 70000 : 10, a[2] + i, "noise"]) }] : r)); } } return seen.join(" "); }
    throw new Error("model: " + k);
  }
  async step(step) {
    if (step.k === "held") { const r = [""]; for (const v of this.held) r.push(await S.show(v)); return r; } if (step.k === "reopen") return [""];
    if (step.k === "deldb") { this.v = 1; this.stores = new Map(); return ["deleted"]; }
    if (step.k === "tx") { step = { ...step, stores: step.stores.filter((s) => this.stores.has(s)) }; if (!step.stores.length) return ["nostores"]; }
    const before = this.snap(), res = [], nHeld = this.held.length; this.doomed = false; if (step.k === "up") this.v++;
    for (const op of step.ops) { try { res.push(await this.op(step, op)); } catch (e) { if (!(e instanceof Fail)) throw e; res.push("!" + e.n); } }
    if (step.end === "abortnow" || this.doomed) { this.back(before); this.held.length = nHeld; return [step.k === "tx" ? "abort null" : "abort"]; } if (step.end === "abort") { this.back(before); return [step.k === "tx" ? "abort null" : "abort", ...res]; }
    return ["complete", ...res];
  }
  async dump() { const o = [`v${this.v}`]; for (const n of [...this.stores.keys()].sort()) { const s = this.stores.get(n), l = [`${n} ${JSON.stringify(s.path)} ${s.auto} #${s.recs.length}`]; for (const [k, v] of s.recs) l.push(`  ${S.showKey(k)} = ${await S.show(v)}`);
    for (const i of [...s.ix.keys()].sort()) { const ix = s.ix.get(i), e = this.entries(s, ix); l.push(`  .${i} ${JSON.stringify(ix.path)} ${ix.unique} ${ix.multi} #${e.length}: ${e.map((x) => S.showKey(x[0]) + "/" + S.showKey(x[1])).join(" ")}`); } o.push(l.join("\n")); } return o; }
}
// One program: `phases` lists of steps. Between phases the harness reloads, restarts, kills or migrates.
export async function generate(seed, phases, { big = 1 } = {}) {
  const rand = rng(seed), int = (n) => Math.floor(rand() * n), chance = (p) => rand() < p, pick = (a) => a[int(a.length)], m = new Model(); let u = seed * 1000;
  const SN = ["s", "t", "u"], IN = ["i", "j", "k"];
  const key = (d = 0) => { const r = rand(); if (r < 0.62) return int(6); if (r < 0.72) return pick([-1, 0.5, 1e300, -Infinity, Infinity, 7.9, 100, 2 ** 31, 2 ** 53, 2 ** 53 - 1, 2 ** 53 - 2, 2 ** 53 + 2]); if (r < 0.8) return { s: pick(["", "a", "b", "é", "\ud800", "\u0000", "a\u0000", "%", "'"]) }; if (r < 0.82) return { s: pick(["k", "ü"]), n: pick([500, 3000, 70000]) }; if (r < 0.88) return { b: Array.from({ length: int(4) }, () => pick([0, 1, 127, 128, 254, 255])) }; if (r < 0.92) return { d: pick([0, -1, 1e12]) }; return d > 1 ? 1 : Array.from({ length: int(3) }, () => key(d + 1)); };
  const few = () => (chance(0.75) ? int(5) : key());
  const size = () => { const r = rand(); return r < 0.35 ? int(200) : r < 0.75 ? pick([65535, 65536, 65537, 60000, 66000, 131072, 40000]) : r < 0.75 + 0.1 * big ? pick([1048576, 1048575, 1048577, 1100000, 2500000]) : 0; };
  // AVOID=slice,multiid,deldb,empty,blob leaves out what triggers bugs we already know, so that they don't hide others.
  const no = (process.env.AVOID ?? "").split(","), bigv = () => { const v = bigv0(); if (no.includes("slice") && v[0] === "slice") v[0] = "blob"; if (no.includes("empty") && ["blob", "file", "blobs"].includes(v[0]) && v[1] < 8) v[1] = 8; if (no.includes("blob") && ["slice", "blob", "file", "blobs"].includes(v[0])) return ["text", v[1], v[2], "noise"]; return v; };
  const bigv0 = () => { const r = rand(); return r < 0.35 ? ["none", 0, int(9)] : r < 0.5 ? ["text", size(), ++u, pick(["flat", "noise", "wide"])] : r < 0.6 ? [pick(["buf", "view"]), size(), ++u] : r < 0.72 ? ["blob", size(), ++u, pick(["", "text/plain"])] : r < 0.8 ? ["file", size(), ++u, pick(["f.txt", "", "ü/\\:*.x", "a b"])] : r < 0.88 ? ["blobs", size(), ++u] : r < 0.93 ? ["slice", size(), ++u] : ["misc", 0, int(10)]; };
  const val = (s) => ({ ...(s?.path === "id" && chance(s.auto ? 0.4 : 0.95) && { id: key() }), ...(chance(0.8) && { a: chance(0.06) ? "bad" : few() }), ...(chance(0.6) && { b: Array.from({ length: int(4) }, () => (chance(0.05) ? "bad" : few())) }), big: bigv() });
  const range = () => { const r = rand(); if (r < 0.5) return [key()]; const x = key(), y = key(), c = cmp(S.key(x), S.key(y)); return c === 0 ? [x] : c < 0 ? [x, y, chance(0.3), chance(0.3)] : [y, x, chance(0.3), chance(0.3)]; };
  const data = (n) => { const s = m.stores.get(n), ix = () => (s.ix.size && chance(0.4) ? pick([...s.ix.keys()]) : null), out = () => (s.path !== null || (s.auto && chance(0.6)) ? null : key()), r = rand(); const held = m.held.length;
    if (r < 0.45) return [chance(0.7) ? "put" : "add", n, out(), val(s)]; if (r < 0.52) return ["get", n, ix(), range()]; if (r < 0.55) return ["getKey", n, ix(), range()]; if (r < 0.63) return ["delete", n, range()]; if (r < 0.65) return ["clear", n]; if (r < 0.68) return ["count", n, ix(), chance(0.5) ? null : range()];
    if (r < 0.73) return [pick(["getAll", "getAllKeys"]), n, ix(), chance(0.6) ? null : range(), pick([0, 0, 1, 2])]; if (r < 0.81) return ["copy", n, s.recs.length && chance(0.8) ? back(pick(s.recs)[0]) : key(), out()]; if (r < 0.88) return ["hold", n, s.recs.length ? back(pick(s.recs)[0]) : key()]; if (r < 0.93 && held) return ["putHeld", n, out(), val(s), int(held), !no.includes("slice") && chance(0.4)];
    return ["walk", n, pick(["next", "prev"]), pick([null, "grow", "shrink", "delete"]), ++u]; };
  const back = (k) => typeof k === "number" ? k : typeof k === "string" ? { s: k } : k instanceof Date ? { d: +k } : Array.isArray(k) ? k.map(back) : { b: [...new Uint8Array(k)] };
  const schema = () => { const have = [...m.stores.keys()], free = SN.filter((n) => !m.stores.has(n)), r = rand(); if (!have.length || (free.length && r < 0.35)) return ["createStore", pick(free), { keyPath: chance(0.4) ? "id" : null, autoIncrement: chance(0.55) }]; const n = pick(have), s = m.stores.get(n), fi = IN.filter((i) => !s.ix.has(i)), hi = [...s.ix.keys()];
    if (r < 0.7 && fi.length) return ["createIndex", n, pick(fi), pick(["a", "b", ["a", "big"], ["b", "a"], "id"]), { unique: chance(0.25), multiEntry: false }].map((x, i, l) => (i === 4 && !Array.isArray(l[3]) && !(no.includes("multiid") && l[3] === "id") && chance(0.5) ? { ...x, multiEntry: true } : x)); if (r < 0.78 && hi.length) return ["deleteIndex", n, pick(hi)]; if (r < 0.86 && hi.length) return ["renameIndex", n, pick(hi), pick(IN)]; if (r < 0.94) return ["renameStore", n, pick(SN)]; return ["deleteStore", n]; };
  const program = [];
  for (let p = 0; p < phases; p++) { m.held = []; const steps = [];
    for (let i = (p ? 1 : 3) + int(4); i--; ) { const r = rand(); let step; const names = [...m.stores.keys()], scratch = async (step, gen, n) => { const keep = m.snap(), h = [...m.held]; if (step.k === "up") m.v++; while (n--) { const op = gen(); step.ops.push(op); try { await m.op(step, op); } catch (e) { if (!(e instanceof Fail)) throw e; if (e.n === "ConstraintError" && step.end === "commit") step.end = ""; /* commit() before a failure is handled aborts; that is tested elsewhere (B1). */ } } m.back(keep); m.held = h; };
      if (!names.length || r < 0.25) { step = { k: "up", ops: [], together: chance(0.6), end: chance(0.75) ? "" : pick(["abort", "abortnow"]) }; await scratch(step, () => (m.stores.size && chance(0.5) ? data(pick([...m.stores.keys()])) : schema()), 1 + int(6)); }
      else if (r < 0.88) { const stores = names.filter(() => chance(0.6)); if (!stores.length) stores.push(names[0]); step = { k: "tx", stores, mode: "readwrite", ops: [], together: chance(0.6), end: chance(0.7) ? pick(["", "", "commit"]) : pick(["abort", "abortnow"]), durability: pick([undefined, undefined, "strict", "relaxed"]) }; await scratch(step, () => data(pick(stores)), 1 + int(7)); }
      else step = { k: pick(["held", "held", "reopen", "reopen", no.includes("deldb") ? "reopen" : "deldb"]) };
      steps.push(step); await m.step(step); }
    steps.push({ k: "held" }); program.push(steps); }
  return program;
}
export async function expect(program) { const m = new Model(), out = []; for (const steps of program) { m.held = []; const o = [[["start"], await m.dump()]]; for (const s of steps) o.push([await m.step(s), await m.dump()]); out.push(o); } return out; }
