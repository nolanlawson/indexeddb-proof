// node storage-shrink.mjs CONFIG EVENTS PHASES SEED[,SEED...]   Reduces each failing program to its smallest form.
import { generate, expect } from "./storage-model.mjs"; import { runBatch, firstDiff, shrink, explain } from "./storage.mjs";
const [config, ev, seeds, only] = process.argv.slice(2), events = ev === "none" ? [] : ev.split(",");
await Promise.all(seeds.split(",").map(async (s) => { let p = await generate(+s, events.length + 1), evs = events; const w = await expect(p), { out } = await runBatch(config, [p], events), d = firstDiff(w, out[0]); if (!d) return console.log(`[${s}] ${config}: no difference this time`);
  p = p.slice(0, d.ph + 1); evs = events.slice(0, d.ph); p[d.ph] = p[d.ph].slice(0, d.s);
  for (let i = 0; i < evs.length; ) { const q = [...p.slice(0, i), [...p[i], ...p[i + 1]], ...p.slice(i + 2)], e = evs.filter((_, j) => j !== i), { out } = await runBatch(config, [q], e); if (firstDiff(await expect(q), out[0])) { p = q; evs = e; } else i++; }
  const w2 = await expect(p), r2 = await runBatch(config, [p], evs), d2 = firstDiff(w2, r2.out[0]); if (!d2) return console.log(`[${s}] ${config}: stopped failing while reducing`); const [best, dd] = await shrink(config, p, evs, d2);
  console.log(`[${s}] ${config} ${evs.length ? "with " + evs : ""}\n` + best.map((ph, i) => (best.length > 1 ? `  phase ${i}\n` : "") + ph.map((x) => "    " + JSON.stringify(x).slice(0, 700)).join("\n")).join("\n") + "\n" + explain(dd).slice(0, 900)); }));
process.exit(0);
