// Random transaction programs. Request r is placed at most once; handlers only refer to later requests.
// A feature is on or off, or a number: how often it is inserted. Compare features only at the same rate.
const rate = (x, usual) => (typeof x === "number" ? x : usual);
export function rng(seed) { let a = seed >>> 0; return () => { a = (a + 0x6d2b79f5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 2 ** 32; }; }
export function random(seed, features) {
  const rand = rng(seed), int = (n) => Math.floor(rand() * n), chance = (p) => rand() < p;
  const nTx = 1 + int(features.maxTx ?? 2), nReq = 1 + int(features.maxReq ?? 4);
  const txs = Array.from({ length: nTx }, () => ({ scope: [[0], [1], [0, 1]][chance(0.6) ? 0 : int(3)], rw: chance(0.85) }));
  const reqs = Array.from({ length: nReq }, () => {
    const tx = int(nTx), scope = txs[tx].scope, k = int(2);
    const kind = chance(0.4) ? "add" : ["put", "get", "delete"][int(3)];
    return { tx, store: scope[int(scope.length)], op: kind === "put" || kind === "add" ? [kind, k, 1 + int(9)] : [kind, k], onsuccess: [], onerror: [] };
  });
  // Values are made unique so that the final contents say which writes survived.
  reqs.forEach((r, i) => { if (r.op.length === 3) r.op[2] = i + 1; });
  const main = [], scripts = [[main, false]];
  const opened = txs.map((_, i) => i);
  for (const t of opened) main.push(["open", t]);
  for (let r = 0; r < nReq; r++) {
    const [s] = r === 0 || chance(0.5) ? scripts[0] : scripts[int(scripts.length)];
    s.push(["place", r]);
    scripts.push([reqs[r].onsuccess, true], [reqs[r].onerror, true]);
  }
  for (const [s, isHandler] of scripts) {
    const at = () => (s === main ? nTx + int(s.length - nTx + 1) : int(s.length + 1));
    if (features.commit && chance(rate(features.commit, 0.35))) s.splice(at(), 0, ["commit", int(nTx)]);
    if (features.abort && chance(rate(features.abort, 0.08))) s.splice(at(), 0, ["abort", int(nTx)]);
    if (isHandler && features.throw && chance(rate(features.throw, 0.08))) s.splice(at(), 0, ["throw"]);
  }
  for (const r of reqs) if (chance(0.5)) r.onerror.splice(int(r.onerror.length + 1), 0, ["prevent"]);
  return { txs, reqs, main };
}
