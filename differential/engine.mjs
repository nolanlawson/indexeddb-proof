// Is the Node engine, whose joining code isn't proved, within the proved transaction model? And do committed transactions add up?
// node engine.mjs SEED COUNT [features]      Runs random programs on ../node, in 8 processes.
// node engine.mjs --serial results/FILE.json Checks saved browser traces and every outcome of the model.
import { fork } from "node:child_process"; import { readFileSync } from "node:fs";
import { random } from "./programs.mjs"; import { oracle } from "./oracle.mjs"; import { kind } from "./rates.mjs"; import { runAll } from "./browser.mjs"; import { text } from "./report.mjs";
// Final data = the committed transactions' successful requests, one transaction after another in creation order; reads agree too.
// This is isolation plus rollback, NOT "all or nothing": it accepts a transaction that commits although one of its requests failed,
// such as Firefox's commit() bug. That part is `FailureAborts` in lean/Idb/Statements.lean.
export const serial = (p, t) => {
  const ev = t.split(" "), done = p.txs.map((_, i) => ev.includes(`T${i}:complete`)), s = [new Map([[0, 100]]), new Map()];
  for (const i of p.txs.keys()) if (done[i]) for (const e of ev) { const m = e.match(/^r(\d+)([=~])(.*)$/); if (!m || p.reqs[m[1]].tx !== i) continue;
    const { op: [k, key, v], store } = p.reqs[m[1]], x = s[store];
    if (m[2] === "~") { if (k !== "add" || !x.has(key)) return false; }
    else if (k === "get") { if (String(x.get(key) ?? "-") !== m[3]) return false; }
    else if (k === "delete") x.delete(key); else if (k === "add" && x.has(key)) return false; else x.set(key, v); }
  return s.every((x, n) => ev.includes(`S${n}{${[...x].sort((a, b) => a[0] - b[0]).map(([a, b]) => `${a}:${b}`)}}`));
};
const [a, b, feats = ""] = process.argv.slice(2);
if (process.send) {
  const lib = await import("../node/lib/index.mjs"); globalThis.indexedDB = lib.indexedDB; process.on("uncaughtException", (e) => { if (e.message !== "scripted") throw e; });
  process.on("message", async (programs) => { process.send(await runAll({ programs, wait: 0, name: "e" })); process.exit(0); });
} else if (a === "--serial") {
  for (const f of process.argv.slice(3)) { const rows = JSON.parse(readFileSync(f)), n = {}; console.log(f.split("/").pop());
    for (const r of rows) { for (const w of ["literal", "only489", "amended"]) for (const o of r.a[w]?.outcomes ?? []) { n[w] ??= [0, 0]; n[w][0]++; if (!serial(r.p, o)) { n[w][1]++; (n[w].ex ??= []).push([r.p, o]); } }
      for (const [x, t] of Object.entries(r.t)) { n[x] ??= [0, 0]; n[x][0]++; if (!serial(r.p, t)) { n[x][1]++; (n[x].ex ??= []).push([r.p, t]); } } }
    for (const [k, v] of Object.entries(n)) { console.log(`  ${k.padEnd(8)} ${v[0]} results, ${v[1]} not serial`); for (const [p, o] of (v.ex ?? []).sort((x, y) => text(x[0]).length - text(y[0]).length).slice(0, 1)) console.log(`      ${text(p)}\n      ${o}`); } }
} else {
  const features = Object.fromEntries(feats.split(",").filter(Boolean).map((f) => { const [k, v] = f.split("="); return [k, v ? +v : true]; }));
  const programs = Array.from({ length: +b }, (_, i) => random(+a + i, features)), answers = oracle(programs), size = Math.ceil(b / 8), traces = [];
  await Promise.all(Array.from({ length: 8 }, (_, i) => new Promise((ok, no) => { const c = fork(process.argv[1]); c.on("message", (r) => { r.forEach((t, j) => (traces[i * size + j] = t)); ok(); }); c.on("exit", (x) => x && no(new Error("exit " + x))); c.send(programs.slice(i * size, (i + 1) * size)); })));
  const n = {}, bad = []; let ns = 0, skipped = 0;
  programs.forEach((p, i) => { if (answers[i].error || !answers[i].amended.finished) return skipped++; const k = kind(p, answers[i].amended.outcomes, traces[i]); n[k] = (n[k] ?? 0) + 1; if (!serial(p, traces[i])) ns++; if (k !== "ok") bad.push([p, answers[i].amended.outcomes, traces[i], k]); });
  console.log(`${feats || "plain"}: ${b} programs, ${skipped} too big; against the proved model ${JSON.stringify(n)}; ${ns} not serial`);
  for (const [p, o, t, k] of bad.sort((x, y) => text(x[0]).length - text(y[0]).length).slice(0, 3)) console.log(`  ${k}: ${text(p)}\n     model  ${o.slice(0, 2).join("\n            ")}\n     engine ${t}`);
}
