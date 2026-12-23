// Random storage programs: large values, blobs, schema changes and aborts, with reloads, restarts, kills and backend migration between phases.
// node storage.mjs SEED COUNT EVENTS [chromium|firefox|webkit|leveldb|sqlite|migrate ...]     e.g. node storage.mjs 1 100 reload,restart,kill leveldb webkit
// Events: reload (new page), idle (all connections closed for 5 s), restart (clean exit), kill (SIGKILL), migrate (Chromium: turn LevelDB data into SQLite)
import { createRequire } from "node:module"; import { createServer } from "node:http"; import { mkdtempSync, readdirSync, readFileSync, readlinkSync, rmSync, writeFileSync, mkdirSync, existsSync } from "node:fs"; import { join } from "node:path"; import { tmpdir } from "node:os";
import { generate, expect } from "./storage-model.mjs";
const pw = createRequire((process.env.PLAYWRIGHT_DIR ?? "/opt/src/browsers") + "/x.js")("playwright"), CANARY = process.env.CHROME_EXE ?? "/opt/src/browsers/canary/chrome-linux64/chrome";
const STAGE = "--enable-features=IdbSqliteOnDiskRollout:stage/MigrateDataToSqliteGentle", src = ["storage-shared.js", "storage-page.js"].map((f) => readFileSync(new URL(f, import.meta.url), "utf8")).join("\n"), sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const CONFIGS = { chromium: ["chromium", []], firefox: ["firefox", []], webkit: ["webkit", []], leveldb: ["chromium", [], CANARY], sqlite: ["chromium", ["--enable-features=IdbSqliteBackingStore"], CANARY], migrate: ["chromium", [], CANARY] };
export function processes(dir) { // The browser that uses this profile, and everything it started.
  const ps = readdirSync("/proc").filter((p) => /^\d+$/.test(p)).flatMap((p) => { try { const st = readFileSync(`/proc/${p}/stat`, "utf8"); return [{ p: +p, up: +st.slice(st.lastIndexOf(")") + 4).split(" ")[0], cmd: readFileSync(`/proc/${p}/cmdline`, "utf8") }]; } catch { return []; } });
  const mine = new Set(ps.filter((x) => x.cmd.includes(dir) && x.p !== process.pid).map((x) => x.p)); for (let n = -1; n !== mine.size; ) { n = mine.size; for (const x of ps) if (mine.has(x.up)) mine.add(x.p); } return [...mine];
}
export async function start1(config, { dir: at, prefs } = {}) { // One browser with its own on-disk profile, for the direct tests.
  const [b, args, exe] = CONFIGS[config], dir = mkdtempSync(join(at ?? tmpdir(), "idb-storage-")), server = createServer((_, r) => { r.setHeader("content-type", "text/html"); r.end("<!doctype html>"); }).listen(0); await new Promise((r) => server.once("listening", r)); let ctx;
  const go = async () => { ctx = await pw[b].launchPersistentContext(dir, { args, ...(exe && { executablePath: exe }), ...(b === "firefox" && prefs && { firefoxUserPrefs: prefs }) }); }; await go();
  return { dir, kind: b, page: async () => { const p = await ctx.newPage(); await p.goto(`http://localhost:${server.address().port}/`); return p; }, restart: async () => { await ctx.close(); await go(); }, kill: async () => { for (const p of processes(dir)) try { process.kill(p, 9); } catch {} await ctx.close().catch(() => {}); await sleep(400); await go(); }, close: async () => { await ctx.close(); server.close(); await sleep(200); rmSync(dir, { recursive: true, force: true, maxRetries: 5 }); } };
}
export async function runBatch(config, programs, events, { pages = 6 } = {}) {
  const [b, args0, exe] = CONFIGS[config], dir = mkdtempSync(join(tmpdir(), "idb-storage-")), server = createServer((_, r) => { r.setHeader("content-type", "text/html"); r.end("<!doctype html>"); }).listen(0); await new Promise((r) => server.once("listening", r));
  const url = `http://localhost:${server.address().port}/`, out = programs.map(() => []), notes = []; let ctx, args = args0;
  const launch = async () => { ctx = await pw[b].launchPersistentContext(dir, { args, ...(exe && { executablePath: exe }) }); await ctx.addInitScript(src); }, page = async () => { const p = await ctx.newPage(); p.on("crash", () => notes.push("PAGE CRASHED")); await p.goto(url); return p; };
  try { await launch();
    for (let ph = 0; ph <= events.length; ph++) {
      const queue = programs.map((_, i) => i), open = [];
      await Promise.all(Array.from({ length: Math.min(pages, programs.length) }, async () => { let p = await page(); open.push(p); for (let i; (i = queue.shift()) !== undefined; ) { try { out[i][ph] = await Promise.race([p.evaluate((a) => runPhase(a), { name: "p" + i, steps: programs[i][ph] }), sleep(90000).then(() => [["PHASE TIMED OUT"]])]); } catch (e) { out[i][ph] = [["PAGE FAILED " + String(e.message).slice(0, 160)]]; p = await page().catch(() => p); } } }));
      const e = events[ph]; if (!e) break;
      if (e === "reload" || e === "idle") { await Promise.all(open.map((p) => p.close().catch(() => {}))); if (e === "idle") await sleep(5000); }
      else if (e === "kill") { const ps = processes(dir); for (const p of ps) try { process.kill(p, 9); } catch {} await ctx.close().catch(() => {}); await sleep(500); notes.push(`killed ${ps.length}`); await launch(); }
      else { await ctx.close(); if (e === "migrate" && config === "migrate") { args = [STAGE]; await launch(); const p = await page(); await p.evaluate(async (n) => { for (let i = 0; i < n; i++) await new Promise((ok, no) => { const r = indexedDB.open("p" + i); r.onerror = () => no(r.error); r.onsuccess = () => { r.result.close(); ok(); }; }); }, programs.length); await p.close(); await sleep(5000);
          const files = readdirSync(dir, { recursive: true }).filter((f) => /IndexedDB/.test(f)); notes.push(`migrated: leveldb ${files.some((f) => /leveldb/.test(f))}, sqlite files ${files.filter((f) => !/leveldb|blob/.test(f)).length}`); await ctx.close(); } await launch(); }
    }
  } finally { await ctx?.close().catch(() => {}); server.close(); await sleep(200); if (process.env.KEEP_PROFILE) notes.push(dir); else rmSync(dir, { recursive: true, force: true, maxRetries: 5 }); }
  return { out, notes };
}
export function firstDiff(want, got) { for (let ph = 0; ph < want.length; ph++) for (let s = 0; s < want[ph].length; s++) { const w = want[ph][s], g = got[ph]?.[s]; if (JSON.stringify(w) !== JSON.stringify(g)) return { ph, s, w, g }; } return null; }
export const cls = (d) => { if (!d) return ""; if (!d.g || typeof d.g[0] === "string") return "broken " + JSON.stringify(d.g).slice(0, 60); return JSON.stringify(d.w[0]) !== JSON.stringify(d.g[0]) ? "result" : "state"; };
export function explain(d) { const f = (x) => (x ? [].concat(x[0], x[1] ?? []).flatMap((s) => String(s).split("\n")) : ["(nothing)"]), w = f(d.w), g = f(d.g); return [...w.filter((l) => !g.includes(l)).slice(0, 5).map((l) => "      want " + l.slice(0, 300)), ...g.filter((l) => !w.includes(l)).slice(0, 5).map((l) => "      got  " + l.slice(0, 300))].join("\n"); }
export async function shrink(config, program, events, want) { // Drops steps and operations for as long as the same kind of difference remains.
  let best = program, d0 = want; for (let round = 0; round < 14; round++) { const tries = []; best.forEach((ph, i) => ph.forEach((s, j) => { tries.push(best.map((x, k) => (k === i ? x.filter((_, l) => l !== j) : x))); if (s.ops?.length > 1) s.ops.forEach((_, o) => tries.push(best.map((x, k) => (k === i ? x.map((y, l) => (l === j ? { ...y, ops: y.ops.filter((_, q) => q !== o) } : y)) : x)))); }));
    if (!tries.length) break; const wants = await Promise.all(tries.map(expect)), { out } = await runBatch(config, tries, events); const hits = tries.map((t, i) => [t, firstDiff(wants[i], out[i])]).filter(([, d]) => d && cls(d) === cls(d0)); if (!hits.length) break; hits.sort((a, b) => JSON.stringify(a[0]).length - JSON.stringify(b[0]).length); [best, d0] = hits[0]; }
  return [best, d0]; }
if (process.argv[1].endsWith("/storage.mjs")) {
  const [seed, count, ev, ...configs] = process.argv.slice(2), events = ev === "none" ? [] : ev.split(","), programs = await Promise.all(Array.from({ length: +count }, (_, i) => generate(+seed + i, events.length + 1))), want = await Promise.all(programs.map(expect));
  mkdirSync(new URL("results", import.meta.url), { recursive: true });
  await Promise.all((configs.length ? configs : ["leveldb", "firefox", "webkit"]).map(async (c) => { const t = Date.now(), { out, notes } = await runBatch(c, programs, events), bad = programs.map((p, i) => ({ i, d: firstDiff(want[i], out[i]) })).filter((x) => x.d);
    let text = `\n### ${c}: ${bad.length} of ${count} programs differ (${programs.flat(2).length} steps, ${Math.round((Date.now() - t) / 1000)} s) ${notes.join("; ")}\n`; const kinds = new Map(); for (const x of bad) { const k = cls(x.d); kinds.set(k, [...(kinds.get(k) ?? []), x]); }
    for (const [k, xs] of kinds) { text += `  ${k}: ${xs.length}, seeds ${xs.slice(0, 12).map((x) => +seed + x.i)}\n`; for (const x of xs.slice(0, 4)) text += `    [${+seed + x.i}] phase ${x.d.ph} step ${x.d.s} ${JSON.stringify(programs[x.i][x.d.ph][x.d.s - 1])?.slice(0, 420)}\n${explain(x.d)}\n`; }
    console.log(text); }));
  process.exit(0);
}
