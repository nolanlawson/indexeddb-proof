// node joined.mjs FIRST_SEED COUNT [features]   e.g. 1 500 commit,abort,throw
// 1. The joined model with plain stores must give exactly the outcomes of the small model (Oracle.lean).
// 2. With key generators and indexes: count the worlds that break part 1, 2 or 3 of "all or nothing".
import { spawnSync } from "node:child_process";
import { random, rng } from "./programs.mjs"; import { text } from "./report.mjs";
const run = (exe, programs) => {
  const r = spawnSync(new URL(`../lean/.lake/build/bin/${exe}`, import.meta.url).pathname, { input: programs.map((p) => JSON.stringify(p)).join("\n"), maxBuffer: 2 ** 31 });
  if (r.status !== 0) throw new Error(`${exe}: ${r.status} ${r.signal} ${r.stderr}`);
  return r.stdout.toString().trim().split("\n").map(JSON.parse);
};
// Turns a program's operations into ones for a store with a generator and two indexes.
export const real = (p, seed) => {
  const rand = rng(seed ^ 0x5eed), pick = (l) => l[Math.floor(rand() * l.length)];
  return { ...p, stores: "real", reqs: p.reqs.map((r, i) => {
    if (r.store !== 0) return r;
    const k = pick([null, null, 1, 2, 3]), v = 1 + Math.floor(rand() * 9);
    return { ...r, op: r.op[0] === "get" ? pick([["get", k], ["count", null, 0], ["getKey", k ?? 0, 0], ["getAll", null, 1]])
      : r.op[0] === "delete" ? pick([["delete", k], ["clear"], ["put", k, v]]) : [r.op[0], k, v] }; }) };
};
const [a, b, feats = ""] = process.argv.slice(2);
const features = Object.fromEntries(feats.split(",").filter(Boolean).map((f) => { const [k, v] = f.split("="); return [k, v ? +v : true]; }));
const programs = Array.from({ length: +b }, (_, i) => random(+a + i, features));
const small = run("oracle", programs), plain = run("joinedOracle", programs.map((p) => ({ ...p, stores: "plain" })));
let same = 0, skipped = 0; const differ = [];
programs.forEach((p, i) => { for (const w of ["literal", "amended"]) {
  if (small[i].error || plain[i].error) throw new Error(small[i].error ?? plain[i].error);
  if (!small[i][w].finished || !plain[i][w].finished) skipped++;
  else if (JSON.stringify(small[i][w].outcomes) === JSON.stringify(plain[i][w].outcomes)) same++; else differ.push([p, w, small[i][w].outcomes, plain[i][w].outcomes]); } });
console.log(`${feats || "plain"}: small and joined model agree ${same}, differ ${differ.length}, too big ${skipped}`);
for (const [p, w, x, y] of differ.slice(0, 1)) console.log(w, text(p), x, y);
const reals = programs.map((p, i) => real(p, +a + i)), out = run("joinedOracle", reals);
for (const w of Object.keys(out[0])) {
  const sum = [0, 0, 0], progs = [0, 0, 0], ex = [];
  let differs = 0;
  out.forEach((r, i) => { if (r.error) throw new Error(r.error); r[w].counts.forEach((c, k) => { sum[k] += c; progs[k] += c > 0; }); for (const [part, o] of r[w].bad) ex[part] = !ex[part] || JSON.stringify(reals[i]).length < JSON.stringify(ex[part][0]).length ? [reals[i], o] : ex[part]; 
    const other = r[w.replace("Undo", "")]; if (other && r[w].finished && other.finished && JSON.stringify(other.outcomes) !== JSON.stringify(r[w].outcomes)) differs++; });
  console.log(`  ${w.padEnd(14)} programs that break part 1: ${progs[0]}, part 2: ${progs[1]}, part 3: ${progs[2]}; outcomes unlike the other way of undoing: ${differs}`);
  for (const [k, e] of Object.entries(ex)) if (process.env.SHOW) console.log(`     part ${k}: ${JSON.stringify(e[0])}\n        ${e[1]}`);
}
