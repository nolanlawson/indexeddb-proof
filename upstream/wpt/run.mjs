// Runs the drafts in this directory with the real testharness.js. node run.mjs
import { createServer } from "node:http"; import { readFileSync, readdirSync } from "node:fs"; import { start } from "../../differential/pages.mjs";
const here = import.meta.dirname, wpt = process.env.WPT ?? "/opt/src/wpt", files = readdirSync(here).filter((f) => f.endsWith(".any.js"));
const server = createServer((q, s) => { const p = q.url; s.setHeader("content-type", p.endsWith(".js") && !p.startsWith("/t/") ? "text/javascript" : "text/html");
  if (p.startsWith("/t/")) return s.end(`<!doctype html><script src=/wpt/resources/testharness.js></script><script src=/wpt/IndexedDB/resources/support.js></script><script>add_completion_callback((ts) => (window.R = ts.map((t) => [t.name, t.status, t.message])))</script><script src=/d/${p.slice(3)}></script>`);
  try { s.end(p.startsWith("/wpt/") ? readFileSync(wpt + p.slice(4)) : readFileSync(here + "/" + p.slice(3))); } catch { s.statusCode = 404; s.end(); } }).listen(0);
await new Promise((r) => server.once("listening", r));
const all = await Promise.all(["chromium", "firefox", "webkit"].map(async (b) => { const br = await start(b), r = {};
  await Promise.all(files.map(async (f) => { const page = await br.page(); page.on("pageerror", (e) => console.log(b, f, String(e).slice(0, 200))); page.on("requestfailed", (q) => console.log(q.url())); page.on("response", (q) => q.status() > 399 && console.log(q.status(), q.url())); await page.goto(`http://localhost:${server.address().port}/t/${f}`); r[f] = await (await page.waitForFunction(() => window.R, null, { timeout: 12000 })).jsonValue(); })); await br.close(); return [b, r]; }));
for (const f of files) { console.log("\n" + f + "\n  C F W"); for (const [i, [name]] of all[0][1][f].entries()) { const got = all.map(([, r]) => r[f][i]); console.log("  " + got.map((g) => (g[1] ? "✗" : "✓")).join(" ") + "  " + name); got.forEach((g, j) => g[1] && console.log("        " + all[j][0] + ": " + g[2].slice(0, 170))); } }
server.close();
