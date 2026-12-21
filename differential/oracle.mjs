import { spawnSync } from "node:child_process";
const exe = new URL("../lean/.lake/build/bin/oracle", import.meta.url).pathname;
export function oracle(programs) {
  const r = spawnSync(exe, { input: programs.map((p) => JSON.stringify(p)).join("\n"), maxBuffer: 2 ** 31 });
  if (r.status !== 0) throw new Error(`oracle: ${r.status} ${r.signal} ${r.stderr}`);
  return r.stdout.toString().trim().split("\n").map(JSON.parse);
}
