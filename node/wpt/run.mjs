// Runs the IndexedDB web-platform-tests: node run.mjs [--engine=fake] [--out=FILE] [--jobs=12] [--readings=JSON] [part of a file name...]
// Every file gets its own process, like a page of its own. Nothing here knows about single tests: manifest.json lists the
// files that can't run in Node at all, with the reason, and every other result is reported as it is.
import { execFile, execFileSync } from "node:child_process";
import { readFileSync, readdirSync, writeFileSync } from "node:fs";
const ROOT = process.env.WPT ?? "/opt/src/wpt", dir = `${ROOT}/IndexedDB`, here = (f) => new URL(f, import.meta.url).pathname;
const options = Object.fromEntries(process.argv.slice(2).filter((a) => a.startsWith("--")).map((a) => a.slice(2).split(/=(.*)/s)));
const only = process.argv.slice(2).filter((a) => !a.startsWith("--")), engine = options.engine ?? "lean", jobs = +(options.jobs ?? 12);
const excluded = JSON.parse(readFileSync(here("manifest.json"), "utf8"));
const files = readdirSync(dir, { recursive: true }).filter((f) => /\.(any|window)\.js$|\.html?$/.test(f) && !f.startsWith("resources/")).sort();
const missing = Object.keys(excluded).filter((f) => !files.includes(f)); if (missing.length) throw new Error(`Not in WPT: ${missing}`);

const runs = files.filter((f) => !(f in excluded) && (!only.length || only.some((o) => f.includes(o)))).flatMap((file) => {
  const text = readFileSync(`${dir}/${file}`, "utf8"), variants = [...text.matchAll(/^\/\/\s*META:\s*variant=(.+)$/gm)].map((m) => m[1]);
  const limit = /META:\s*timeout=long|name="?timeout"? content="?long/.test(text) ? 45000 : 10000;   // browsers get 60 and 10 s
  return (variants.length ? variants : [""]).map((variant) => ({ file, variant, limit }));
});
const env = { ...process.env, IDB_ENGINE: engine, IDB_READINGS: options.readings ?? "" };
const start = Date.now(), results = []; let next = 0;
async function worker() {
  while (next < runs.length) {
    const run = runs[next++], t = Date.now();
    const once = () => new Promise((done) => execFile(process.execPath, [here("run-one.mjs"), run.file, run.variant, String(run.limit)],
      { env, timeout: run.limit + 5000, killSignal: "SIGKILL", maxBuffer: 2 ** 28 }, (error, stdout, stderr) => {
        const line = stdout.split("\n").findLast((l) => l.startsWith("RESULT "));
        done(line ? JSON.parse(line.slice(7)) : { harness: "CRASH", message: `${error?.signal ?? error?.code}: ${stderr.slice(-500)}`, tests: [] });
      }));
    let r = await once();
    // A process that died without results gets a second chance: a busy machine can refuse to start threads.
    if (r.harness === "CRASH") r = { crashedFirst: r.message, ...(await once()) };
    results.push({ file: run.file + run.variant, ms: Date.now() - t, ...r });
  }
}
await Promise.all(Array.from({ length: jobs }, worker));
results.sort((a, b) => (a.file < b.file ? -1 : 1));

const count = (s) => results.reduce((n, r) => n + r.tests.filter((t) => t.status === s).length, 0);
const totals = { passed: count("PASS"), failed: count("FAIL"), timedOut: count("TIMEOUT"), notRun: count("NOTRUN") + count("PRECONDITION_FAILED"),
  filesRun: new Set(runs.map((r) => r.file)).size, fileVariantsRun: runs.length, filesExcluded: only.length ? undefined : Object.keys(excluded).length,
  filesRerunAfterCrash: results.filter((r) => r.crashedFirst).length, harnessErrors: results.filter((r) => r.harness !== "OK").length, filesAllPassed: results.filter((r) => r.harness === "OK" && r.tests.every((t) => t.status === "PASS")).length };
for (const r of results) {
  if (r.harness !== "OK") console.log(`${r.harness}  ${r.file}  ${r.message ?? ""}`);
  for (const t of r.tests) if (t.status !== "PASS") console.log(`${t.status}  ${r.file}  ${t.name}\n        ${(t.message ?? "").slice(0, 300)}`);
}
console.log(totals, `${((Date.now() - start) / 1000).toFixed(1)} s`);
if (!only.length || options.out) {
  const commit = execFileSync("git", ["-C", ROOT, "rev-parse", "HEAD"]).toString().trim();
  writeFileSync(options.out ?? here(engine === "lean" ? "../wpt-results.json" : `../wpt-results-${engine}.json`),
    JSON.stringify({ engine, wpt: commit, node: process.version, readings: options.readings, totals, excluded, results }, null, 1) + "\n");
}
