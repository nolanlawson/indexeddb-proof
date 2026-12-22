export const BROWSERS = process.env.BROWSERS?.split(",") ?? ["chromium", "firefox", "webkit"];
// Runs fn({ programs, name }) in several tabs of each browser. Gives { version, results } for each.
import { createRequire } from "node:module";
import { createServer } from "node:http";
import { mkdtempSync, readdirSync, rmSync } from "node:fs";
import { join } from "node:path";
import { tmpdir } from "node:os";
const pw = createRequire((process.env.PLAYWRIGHT_DIR ?? "/opt/src/browsers") + "/x.js")("playwright");
// PROFILE=disk uses a normal on-disk profile. Playwright's default is a private one, which may store data differently.
// CHROME_EXE picks another Chromium, CHROME_ARGS adds flags (e.g. --enable-features=IdbSqliteBackingStore), BROWSERS=chromium limits the set,
// KEEP_PROFILE prints the on-disk profile's IndexedDB files, which show the storage backend. In-memory Chromium contexts use SQLite.
export async function start(b) {
  const opts = b === "chromium" ? { ...(process.env.CHROME_EXE && { executablePath: process.env.CHROME_EXE }), args: (process.env.CHROME_ARGS ?? "").split(" ").filter(Boolean) } : {};
  if (process.env.PROFILE !== "disk") { const browser = await pw[b].launch(opts); return { version: browser.version(), page: async () => (await browser.newContext()).newPage(), close: () => browser.close() }; }
  const dir = mkdtempSync(join(tmpdir(), "idb-profile-")), context = await pw[b].launchPersistentContext(dir, opts);
  const plain = await pw[b].launch(opts), version = plain.version(); await plain.close();
  return { version: version + " (disk)", page: () => context.newPage(), close: async () => { await context.close();
    if (process.env.KEEP_PROFILE) console.log("  on disk:", [...new Set(readdirSync(dir, { recursive: true }).filter((f) => /indexed_?db/i.test(f)).map((f) => f.replace(/\d{3,}|[0-9a-f]{16,}/g, "N")))].slice(0, 12).join("  "));
    rmSync(dir, { recursive: true, force: true }); } };
}
export async function inPages(fn, programs, chunk = 50, { pages = 4, browsers = BROWSERS } = {}) {
  const server = createServer((_, res) => { res.setHeader("content-type", "text/html"); res.end("<!doctype html>"); }).listen(0);
  await new Promise((r) => server.once("listening", r));
  const out = Object.fromEntries(await Promise.all(browsers.map(async (b) => {
    const browser = await start(b), results = [];
    const chunks = []; for (let i = 0; i < programs.length; i += chunk) chunks.push(i);
    await Promise.all(Array.from({ length: pages }, async () => {
      const page = await browser.page(); await page.goto(`http://localhost:${server.address().port}/`);
      for (let at; (at = chunks.shift()) !== undefined; ) (await page.evaluate(fn, { programs: programs.slice(at, at + chunk), name: `p${at}` })).forEach((r, i) => (results[at + i] = r));
    }));
    await browser.close(); return [b, { version: browser.version, results }];
  })));
  server.close(); return out;
}
