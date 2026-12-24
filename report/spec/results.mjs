// Runs the page's own example code in three browsers and fakeIndexedDB, and writes the results into index.html.
// node results.mjs [--write]
import { createRequire } from "node:module"; import fs from "node:fs"; import http from "node:http";
const file = import.meta.dirname + "/index.html", page = fs.readFileSync(file, "utf8"), N = 10;
const src = page.match(/<script id="snips">([\s\S]*?)<\/script>/)[1] + "\n;globalThis.SNIPS = SNIPS; globalThis.runSnip = runSnip;";
const pw = createRequire("/opt/src/browsers/x.js")("playwright"), all = {};
const srv = http.createServer((q, r) => { r.setHeader("content-type", "text/html"); r.end("<!doctype html>"); }).listen(0), url = "http://localhost:" + srv.address().port;
const add = (b, o) => { for (const k in o) { const c = ((all[k] ??= {})[b] ??= {}); c[o[k]] = (c[o[k]] || 0) + 1; } };
const every = "Promise.all(Object.keys(SNIPS).map(async (k) => [k, await runSnip(k, indexedDB).catch((e) => 'failed: ' + e)])).then(Object.fromEntries)";
process.on("uncaughtException", (e) => { if (e.message !== "oops") throw e; });
await Promise.all([...["chromium", "firefox", "webkit"].map(async (n) => { const b = await pw[n].launch();
  for (let i = 0; i < N; i++) { const p = await b.newPage(); await p.goto(url); await p.evaluate("window.onerror = () => true;" + src + ";0"); add(n, await p.evaluate(every)); await p.close(); } await b.close(); }),
(async () => { const f = await import("/opt/src/fakeIndexedDB/build/esm/index.js"); globalThis.indexedDB = f.indexedDB ?? f.default; (0, eval)(src); for (let i = 0; i < N; i++) add("fake", await (0, eval)(every)); })()]);
srv.close(); const flat = {};
for (const k in all) { flat[k] = {}; for (const b of ["chromium", "firefox", "webkit", "fake"]) { const r = Object.keys(all[k][b]); console.log(k.padEnd(4), b.padEnd(9), JSON.stringify(all[k][b])); flat[k][b] = r.join(" or "); } }
if (process.argv.includes("--write")) fs.writeFileSync(file, page.replace(/const RESULTS = .*?<\/script>/, () => "const RESULTS = " + JSON.stringify(flat) + "</script>"));
