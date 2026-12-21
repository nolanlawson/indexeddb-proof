// Runs fn({ programs, name }) in several tabs of each browser. Gives { version, results } for each.
import { createRequire } from "node:module";
import { createServer } from "node:http";
import { mkdtempSync, rmSync } from "node:fs";
import { join } from "node:path";
import { tmpdir } from "node:os";
const pw = createRequire((process.env.PLAYWRIGHT_DIR ?? "/opt/src/browsers") + "/x.js")("playwright");
// PROFILE=disk uses a normal on-disk profile. Playwright's default is a private one, which may store data differently.
export async function start(b) {
  if (process.env.PROFILE !== "disk") { const browser = await pw[b].launch(); return { version: browser.version(), page: async () => (await browser.newContext()).newPage(), close: () => browser.close() }; }
  const dir = mkdtempSync(join(tmpdir(), "idb-profile-")), context = await pw[b].launchPersistentContext(dir);
  const plain = await pw[b].launch(), version = plain.version(); await plain.close();
  return { version: version + " (disk)", page: () => context.newPage(), close: async () => { await context.close(); rmSync(dir, { recursive: true, force: true }); } };
}
export async function inPages(fn, programs, chunk = 50, { pages = 4, browsers = ["chromium", "firefox", "webkit"] } = {}) {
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
