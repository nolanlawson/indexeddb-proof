// node report.mjs N literal|amended files...: the N smallest programs for each kind of disagreement.
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
export const bare = (t) => t.replace(/(T\d:abort):\w+/g, "$1");
// What each transaction saw, ignoring how events of different transactions interleave, plus the final contents.
export const perTx = (p, t) => {
  const own = {}; for (const e of bare(t).split(" ")) {
    const m = e.match(/^r(\d+)/), k = m ? p.reqs[m[1]].tx : e.match(/^(?:T|commit|abort)(\d+)/)?.[1] ?? "S"; (own[k] ??= []).push(e); }
  return JSON.stringify(Object.entries(own).sort());
};
export const classify = (p, allowed, t) => allowed.includes(t) ? "ok" : allowed.some((a) => bare(a) === bare(t)) ? "tx.error"
  : allowed.some((a) => perTx(p, a) === perTx(p, t)) ? "order" : "TRACE";
export const text = (p) => {
  const one = ([k, x]) => (k === "place" ? req(x) : k === "open" ? `open T${x}(${p.txs[x].scope}${p.txs[x].rw ? "" : " ro"})` : x === undefined ? k : `${k} T${x}`);
  const body = (s) => s.map(one).join("; ");
  const req = (r) => { const d = p.reqs[r]; return `r${r}=T${d.tx}.S${d.store}.${d.op[0]}(${d.op.slice(1)})` + (d.onsuccess.length ? ` {ok: ${body(d.onsuccess)}}` : "") + (d.onerror.length ? ` {err: ${body(d.onerror)}}` : ""); };
  return body(p.main);
};
if (process.argv[1] === fileURLToPath(import.meta.url)) {
const [n, which, ...files] = process.argv.slice(2);
const kinds = new Map();
let total = 0;
for (const f of files) for (const r of JSON.parse(readFileSync(f))) {
  total++;
  const allowed = r.a[which].outcomes;
  const kind = Object.entries(r.t).map(([b, t]) => `${b}:${classify(r.p, allowed, t)}`).join(" ");
  if (!/TRACE|tx|order/.test(kind)) continue;
  if (!kinds.has(kind)) kinds.set(kind, []); kinds.get(kind).push(r);
}
console.log(`${total} programs against ${which}`);
for (const [k, rs] of [...kinds].sort((a, b) => b[1].length - a[1].length)) {
  console.log(`\n## ${rs.length}x ${k}`);
  for (const r of rs.sort((a, b) => text(a.p).length - text(b.p).length).slice(0, +n)) {
    console.log(`  [${r.seed}] ${text(r.p)}`); for (const a of r.a[which].outcomes.slice(0, 3)) console.log(`     ${which.slice(0, 7)}   ${a}`);
    for (const [b, t] of Object.entries(r.t)) console.log(`     ${b.padEnd(9)} ${t}`);
  }
}
}
