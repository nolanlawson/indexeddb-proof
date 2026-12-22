// Opens every .html file here from file:// in each browser with an on-disk profile, and prints what it shows. node run.mjs
// Takes the same variables as ../../differential/pages.mjs: BROWSERS, CHROME_EXE, CHROME_ARGS.
import { readdirSync } from "node:fs"; process.env.PROFILE = "disk"; const { BROWSERS, start } = await import("../../differential/pages.mjs");
const files = readdirSync(import.meta.dirname).filter((f) => f.endsWith(".html")), out = await Promise.all(BROWSERS.map(async (b) => { const br = await start(b), r = {};
  for (const f of files) { const p = await br.page(); await p.goto("file://" + import.meta.dirname + "/" + f); r[f] = await p.waitForFunction(() => document.getElementById("display").textContent, null, { timeout: 5000 }).then((h) => h.jsonValue(), () => "timed out"); await p.close(); }
  await br.close(); return [b + " " + br.version, r]; }));
for (const f of files) { console.log(f); for (const [b, r] of out) console.log("  " + b.padEnd(32) + r[f]); }
