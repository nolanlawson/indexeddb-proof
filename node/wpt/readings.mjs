// Runs WPT once for each place where the engine departs from the letter of the spec, with that one place set back to the
// letter, and prints which tests change. No change means that WPT doesn't cover the difference. Writes wpt-readings.json.
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os"; import { join } from "node:path";
const dir = mkdtempSync(join(tmpdir(), "wpt-")), out = join(dir, "out.json"), here = (f) => new URL(f, import.meta.url).pathname;
function run(readings) {
  spawnSync(process.execPath, [here("run.mjs"), `--out=${out}`, `--readings=${JSON.stringify(readings)}`], { maxBuffer: 2 ** 28 });
  return new Map(JSON.parse(readFileSync(out)).results.flatMap((r) => [[`${r.file} (harness)`, r.harness === "OK" ? "OK" : `${r.harness}: ${r.message}`], ...r.tests.map((t) => [`${r.file} | ${t.name}`, t.status])]));
}
const usual = run({}), result = {};
const flags = [...["cleanupOnlyActive", "throwTerminates", "failureDooms", "serial", "dropNew", "committedOnly", "abortFails", "positionalCount"].map((k) => ({ [k]: false })), { eager: true }, { eager: true, failureDooms: false }, { eager: true, throwTerminates: false }];
for (const readings of flags) {
  const now = run(readings), name = JSON.stringify(readings);
  result[name] = [...new Set([...usual.keys(), ...now.keys()])].filter((k) => usual.get(k) !== now.get(k)).map((k) => `${usual.get(k)} -> ${now.get(k)}  ${k}`);
  console.log(`${name}: ${result[name].length} changes`); for (const l of result[name].slice(0, 12)) console.log(`   ${l}`);
}
writeFileSync(here("../wpt-readings.json"), JSON.stringify(result, null, 1) + "\n"); rmSync(dir, { recursive: true });
