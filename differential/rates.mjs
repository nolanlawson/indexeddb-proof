// Counts how often browsers differ from each version of the spec. node rates.mjs results/FILE.json ...
// error: only transaction.error differs. order: the same events, in another order across transactions.
// idle: abort() refused on a blocked transaction without requests, which the text allows (S5). other: anything else.
import { readFileSync } from "node:fs"; import { bare, classify } from "./report.mjs";
const bag = (t) => bare(t).split(" ").sort().join(" ");
export const kind = (p, allowed, t) => {
  const c = classify(p, allowed, t); if (c === "ok") return "ok"; if (c === "tx.error") return "error";
  if (c === "order" || allowed.some((a) => bag(a) === bag(t))) return "order";
  const idle = [...t.matchAll(/abort(\d)!InvalidStateError/g)].some(([, x]) => !p.reqs.some((q, i) => q.tx == x && new RegExp(`(^| )r${i}[=~]`).test(t)) && !allowed.some((a) => a.includes(`abort${x}!`)));
  return idle ? "idle" : "other";
};
if (process.argv[1]?.endsWith("rates.mjs")) for (const f of process.argv.slice(2)) { const rows = JSON.parse(readFileSync(f)); console.log(f.split("/").pop(), rows.length);
  for (const which of ["literal", "only489", "amended"]) for (const b of Object.keys(rows[0].t)) { const n = { error: 0, other: 0, idle: 0, order: 0, ok: 0 };
    for (const r of rows) if (r.a[which]) n[kind(r.p, r.a[which].outcomes, r.t[b])]++; console.log(`  ${which} ${b.padEnd(8)} error+other ${String(n.error + n.other).padStart(4)}  ${JSON.stringify(n)}`); } }
