// node fuzz.mjs SEED COUNT [features, comma separated] [wait ms] -> results/NAME.json and a summary
import { mkdirSync, writeFileSync } from "node:fs";
import { random } from "./programs.mjs"; import { oracle } from "./oracle.mjs"; import { classify } from "./report.mjs"; import { runInBrowsers } from "./browser.mjs";
const [seed, count, feats = "", wait = "0"] = process.argv.slice(2);
const features = Object.fromEntries(feats.split(",").filter(Boolean).map((f) => { const [k, v] = f.split("="); return [k, v ? +v : true]; }));
const programs = Array.from({ length: +count }, (_, i) => random(+seed + i, features));
const t0 = Date.now(), answers = oracle(programs), t1 = Date.now();
const runs = await runInBrowsers(programs, { wait: +wait }), t2 = Date.now();
const capped = answers.filter((a) => a.error || !a.literal.finished || !a.amended.finished).length;
const rows = programs.map((p, i) => ({ seed: +seed + i, p, a: answers[i], t: Object.fromEntries(Object.entries(runs).map(([b, r]) => [b, r.traces[i]])) }))
  .filter((r) => !r.a.error && r.a.literal.finished && r.a.amended.finished);
const count_ = (f) => rows.filter(f).length;
console.log(`${feats || "plain"} wait=${wait}: ${rows.length} programs (${capped} too big), oracle ${t1 - t0} ms, browsers ${t2 - t1} ms`);
console.log(`  spec, literal, allows more than one ending: ${count_((r) => r.a.literal.outcomes.length > 1)}; amendments change the endings: ${count_((r) => r.a.literal.outcomes.join() !== r.a.amended.outcomes.join())}`);
for (const which of ["literal", "amended"]) for (const b of Object.keys(runs)) {
  const n = {}; for (const r of rows) { const c = classify(r.p, r.a[which].outcomes, r.t[b]); n[c] = (n[c] ?? 0) + 1; }
  console.log(`  ${which} ${b.padEnd(9)} ${JSON.stringify(n)}`);
}
console.log(`  browsers disagree with each other: ${count_((r) => new Set(Object.values(r.t)).size > 1)}`);
mkdirSync(new URL("results", import.meta.url), { recursive: true });
writeFileSync(new URL(`results/${feats.replace(/\W/g, "_") || "plain"}-${seed}-w${wait}.json`, import.meta.url), JSON.stringify(rows));
