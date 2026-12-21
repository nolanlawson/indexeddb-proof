// How expensive is it to put the engine in another process? Compares a blocking (synchronous) FIFO
// round trip, which would let even sync API checks run in the engine, with async pipelined messages.
import { spawn, execFileSync } from "node:child_process";
import fs from "node:fs"; import os from "node:os"; import path from "node:path";
const dir = fs.mkdtempSync(path.join(os.tmpdir(), "idb-")), a = dir + "/a", b = dir + "/b";
execFileSync("mkfifo", [a, b]);
const cat = spawn("sh", ["-c", `exec cat < ${a} > ${b}`]);
const w = fs.openSync(a, "w"), r = fs.openSync(b, "r");
for (const size of [64, 1024, 16384]) {
  const msg = Buffer.alloc(size, 1), buf = Buffer.alloc(size), N = 20000, t = [];
  for (let i = 0; i < N; i++) {
    const s = process.hrtime.bigint(); fs.writeSync(w, msg);
    for (let n = 0; n < size;) n += fs.readSync(r, buf, n, size - n);
    t.push(Number(process.hrtime.bigint() - s) / 1000);
  }
  t.sort((x, y) => x - y);
  console.log(`sync round trip ${size}B: p50 ${t[N >> 1].toFixed(1)}us  p99 ${t[(N * .99) | 0].toFixed(1)}us`);
}
fs.closeSync(w); fs.closeSync(r);
const c = spawn("cat", { stdio: ["pipe", "pipe", "inherit"] }); let got = 0; const M = 200000, m = Buffer.alloc(64, 1);
const s = performance.now(); c.stdout.on("data", (d) => { got += d.length; if (got === M * 64) { console.log(`async pipelined 64B: ${(M / (performance.now() - s) * 1000 | 0)} msg/s`); c.kill(); fs.rmSync(dir, { recursive: true }); } });
for (let i = 0; i < M; i += 100) c.stdin.write(Buffer.concat(Array(100).fill(m)));
