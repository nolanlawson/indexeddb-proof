const { run } = require("./build/idb.node");
const names = ["pending", "complete", "aborted"], show = (f, m) => names[run(f, Uint8Array.from(m))];
const slow = [0, 1, 2, 3], fast = [0, 2, 3, 1, 4, 5];
console.log("spec:  slow engine", show(false, slow), "| fast engine", show(false, fast));
console.log("fixed: slow engine", show(true, slow), "| fast engine", show(true, fast));
const m = Uint8Array.from(fast), ts = [];
for (let i = 0; i < 200000; i++) { const a = process.hrtime.bigint(); run(false, m); ts.push(Number(process.hrtime.bigint() - a)); }
ts.splice(0, 20000); ts.sort((a, b) => a - b);
console.log(`call: p50 ${ts[ts.length >> 1]} ns, p99 ${ts[Math.floor(ts.length * .99)]} ns`);
