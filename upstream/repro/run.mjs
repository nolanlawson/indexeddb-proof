// Opens every .html file here from file:// in each browser with an on-disk profile, and prints what it shows. ONLY=B9 node run.mjs
// Takes the same variables as ../../differential/pages.mjs: BROWSERS, CHROME_EXE, CHROME_ARGS.
import { readdirSync } from "node:fs"; process.env.PROFILE = "disk"; const { BROWSERS, start } = await import("../../differential/pages.mjs");
const files = readdirSync(import.meta.dirname).filter((f) => f.endsWith(".html") && f !== "safari-check.html" && f.match(process.env.ONLY ?? "")), out = await Promise.all(BROWSERS.map(async (b) => { const br = await start(b), r = {};
  const open = async (f) => { const p = await br.page(); await p.goto("file://" + import.meta.dirname + "/" + f); const t = await p.waitForFunction(() => document.getElementById("display").textContent, null, { timeout: 5000 }).then((h) => h.jsonValue(), () => "timed out"); await p.close(); return t; };
  for (const f of files) { r[f] = await open(f); if (r[f].startsWith("Written")) r[f] = await open(f); } // Some pages need a second visit.
  await br.close(); return [b + " " + br.version, r]; }));
for (const f of files) { console.log(f); for (const [b, r] of out) console.log("  " + b.padEnd(32) + r[f]); }
