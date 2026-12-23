// Compares the plain JavaScript model (storage-model.mjs) with the Lean data model where they overlap: put, add, get, getKey, count, getAll, delete and clear,
// with every kind of key, four kinds of index and a key generator. Cursors, one-sided ranges and reverse reads are left out, because the JavaScript model has none.
// node two-models.mjs SEED COUNT      MODEL=file uses another copy of the JavaScript model, to check that this test notices planted mistakes.
import { generator, model as lean, pretty } from "./data.mjs"; import { pathToFileURL } from "node:url"; import { resolve } from "node:path";
const { Model } = await import(process.env.MODEL ? pathToFileURL(resolve(process.env.MODEL)) : "./storage-model.mjs"), { S } = globalThis, [seed, count] = process.argv.slice(2).map(Number);
const buf = new DataView(new ArrayBuffer(8)), enc = (x) => { buf.setFloat64(0, Math.abs(x)); const n = buf.getBigUint64(0); return String(x < 0 ? -n : n); }, dec = (t) => { const n = BigInt(t); buf.setBigUint64(0, n < 0n ? -n : n); const x = buf.getFloat64(0); return n < 0n ? -x : x; };
const js = ([t, v]) => t === "n" ? dec(v) : t === "d" ? new Date(dec(v)) : t === "s" ? String.fromCharCode(...v) : t === "b" ? new Uint8Array(v).buffer : v.map(js);
const showKey = (k) => k === undefined ? "-" : typeof k === "number" ? "n" + enc(k) : k instanceof Date ? "d" + enc(+k) : typeof k === "string" ? "s" + Array.from({ length: k.length }, (_, i) => k.charCodeAt(i)).join(".") : k instanceof ArrayBuffer ? "b" + [...new Uint8Array(k)].join(".") : `[${k.map(showKey)}]`;
// The model is used as it is. Only the helpers that build and print values change, so that both sides speak the Lean program's format.
S.key = (k) => k; S.value = (v) => ({ ...v }); S.show = (v) => v; S.showKey = showKey;
const READS = ["get", "getKey", "count", "getAll"], KEEP = [...READS, "put", "add", "delete", "clear"], ALL = [[0, null], [0, 0], [0, 1], [0, 2], [0, 3], [1, null], [1, 0]];
const two = (r) => (r && (!r[0] || !r[1]) ? null : r);
function program(s) { const ops = generator(s).filter((o) => KEEP.includes(o[0])).map((o) => o[0] === "delete" ? ["delete", o[1], two(o[2])] : READS.includes(o[0]) ? [...o.slice(0, 3), two(o[3]), ...(o[0] === "getAll" ? [o[4], "next"] : [])] : o); return [...ops, ...ALL.map(([st, ix]) => ["getAll", st, ix, null, 0, "next"])]; }
async function run(ops) {
  const m = new Model(), up = { k: "up" }, ix = (u, me) => ({ unique: u, multiEntry: me }), out = [], range = (r) => (r === null ? null : JSON.stringify(r[0]) === JSON.stringify(r[1]) && !r[2] && !r[3] ? [js(r[0])] : [js(r[0]), js(r[1]), r[2], r[3]]);
  for (const o of [["createStore", "0", { keyPath: null, autoIncrement: false }], ["createStore", "1", { keyPath: null, autoIncrement: true }], ["createIndex", "0", "0", "i0", ix(false, false)], ["createIndex", "0", "1", "i1", ix(true, false)], ["createIndex", "0", "2", "i2", ix(false, true)], ["createIndex", "0", "3", "i3", ix(true, true)], ["createIndex", "1", "0", "i0", ix(true, false)]]) await m.op(up, o);
  for (const [k, st, ...a] of ops) { const op = (...x) => m.op(up, [x[0], String(st), ...x.slice(1)]), i = a[0] === null ? null : String(a[0]); let r;
    try {
      if (k === "put" || k === "add") { const v = { v: a[1] }; a[2].forEach((ik, n) => { if (ik[0] === "one") v["i" + n] = js(ik[1]); else if (ik[0] === "many") v["i" + n] = ik[1].map(js); }); r = await op(k, a[0] && js(a[0]), v); }
      else if (k === "delete") { await op("delete", range(a[0])); r = "done"; } else if (k === "clear") { await op("clear"); r = "done"; }
      else if (k === "get") { const v = await op("get", i, range(a[1])); r = v ? "v" + v.v : "-"; } else if (k === "getKey") r = await op("getKey", i, range(a[1])); else if (k === "count") r = "#" + (await op("count", i, range(a[1])));
      else { const vs = await op("getAll", i, range(a[1]), a[2]), ks = await op("getAllKeys", i, range(a[1]), a[2]); r = vs.map((v) => v.v).join() + "|" + ks; // Whole index entries, where nothing is left out:
        if (i !== null && a[1] === null && !a[2]) { const s = m.stores.get(String(st)); r += "|" + m.entries(s, s.ix.get(i)).map((e) => showKey(e[0])); } }
    } catch (e) { if (!e.n) throw e; r = "~" + e.n; } out.push(r); }
  return out;
}
const same = (o, l) => { if (o[0] !== "getAll") return l.replace("!", "~"); const rs = l ? l.split(" ").map((x) => x.split("/")) : []; let r = rs.map((x) => x[2]).join() + "|" + rs.map((x) => x[1]); if (o[2] !== null && o[3] === null && !o[4]) r += "|" + rs.map((x) => x[0]); return r; };
const ps = Array.from({ length: count }, (_, i) => program(seed + i)), ls = lean(ps); let bad = 0, errors = 0, found = 0;
for (let i = 0; i < count; i++) { const got = await run(ps[i]), want = ps[i].map((o, j) => same(o, ls[i][j])), at = got.findIndex((g, j) => g !== want[j]); errors += got.filter((g) => g[0] === "~").length; found += ps[i].filter((o, j) => READS.includes(o[0]) && !["-", "#0", "|", "||"].includes(got[j])).length;
  if (at >= 0 && bad++ < 3) console.log(`  [${seed + i}] step ${at} ${pretty(JSON.stringify(ps[i][at]))}\n     lean ${pretty(want[at])}\n     js   ${pretty(got[at])}`); }
console.log(`${count} programs, ${ps.flat().length} operations (${errors} failed as expected or not, ${found} reads found something): ${bad} programs differ`);
