// Hand-written minimal programs, in the notation of programs.mjs. node probes.mjs
import { oracle } from "./oracle.mjs"; import { runInBrowsers } from "./browser.mjs"; import { classify, text } from "./report.mjs";
const T = { scope: [0, 1], rw: true };
const req = (op, onsuccess = [], onerror = [], tx = 0, store = 0) => ({ tx, store, op, onsuccess, onerror });
const P = (r) => ["place", r], C = ["commit", 0], A = ["abort", 0], V = ["prevent"], X = ["throw"], O = ["open", 0];
const one = (reqs, main) => ({ txs: [T], reqs, main: [O, ...main] });
const put = ["put", 1, 7], put2 = ["put", 2, 8], add = ["add", 0, 9], get = ["get", 0];
export const probes = {
  "F1 failing add is last, all in creating task (WPT)": one([req(put), req(add)], [P(0), P(1), C]),
  "F2 failing add is NOT last, creating task": one([req(put), req(add), req(put2)], [P(0), P(1), P(2), C]),
  "F3 failing add is last, commit() in a success handler": one([req(put, [P(1), C]), req(add)], [P(0)]),
  "F4 as F3, with the commit() in another request's handler": one([req(put, [C]), req(add)], [P(0), P(1)]),
  "H1 onerror: commit()": one([req(put), req(add, [], [C])], [P(0), P(1)]),
  "H2 onerror: commit(); preventDefault()": one([req(put), req(add, [], [C, V])], [P(0), P(1)]),
  "H3 onerror: preventDefault(); commit()": one([req(put), req(add, [], [V, C])], [P(0), P(1)]),
  "W1 onerror: commit(); get(); preventDefault()": one([req(put), req(add, [], [C, P(2), V]), req(get)], [P(0), P(1)]),
  "W2 onerror: preventDefault(); commit(); get()": one([req(put), req(add, [], [V, C, P(2)]), req(get)], [P(0), P(1)]),
  "W3 onerror: preventDefault(); commit(); commit()": one([req(put), req(add, [], [V, C, C])], [P(0), P(1)]),
  "W4 onsuccess: commit(); get()": one([req(put, [C, P(1)]), req(get)], [P(0)]),
  "W5 onerror: preventDefault(); commit(); abort()": one([req(put), req(add, [], [V, C, A])], [P(0), P(1)]),
  "S1 last onsuccess throws": one([req(put, [X])], [P(0)]),
  "S2 onsuccess: commit(); throw": one([req(put, [C, X])], [P(0)]),
  "S3 creating task: put; commit(); onsuccess throws": one([req(put, [X])], [P(0), C]),
  "S4 creating task: add(dup); commit(); onerror throws": one([req(put), req(add, [], [X])], [P(0), P(1), C]),
  "S5 onerror: preventDefault(); commit(); throw": one([req(put), req(add, [], [V, C, X])], [P(0), P(1)]),
  "A1 onerror: abort()": one([req(add, [], [A])], [P(0)]),
  "A2 onerror: preventDefault(); abort()": one([req(add, [], [V, A])], [P(0)]),
  "A3 onsuccess: abort(); throw": one([req(put, [A, X])], [P(0)]),
  "E1 put; commit() in creating task; onsuccess: commit()": one([req(put, [C])], [P(0), C]),
  "E2 put; commit() in creating task; onsuccess: put": one([req(put, [P(1)]), req(put2)], [P(0), C]),
};
if (process.argv[1].endsWith("probes.mjs")) {
  const names = Object.keys(probes), N = 20, programs = names.flatMap((n) => Array(N).fill(probes[n]));
  const answers = oracle(names.map((n) => probes[n])), runs = await runInBrowsers(programs);
  names.forEach((n, i) => {
    console.log(`\n${n}\n   ${text(probes[n])}`);
    for (const w of ["literal", "amended"]) console.log(`   ${w.padEnd(9)} ${answers[i][w].outcomes.join("\n             ")}`);
    for (const [b, r] of Object.entries(runs)) {
      const c = {}; for (const t of r.traces.slice(i * N, (i + 1) * N)) c[t] = (c[t] ?? 0) + 1;
      for (const [t, k] of Object.entries(c)) console.log(`   ${b.padEnd(9)} ${t}   (${k}/${N}, ${classify(probes[n], answers[i].amended.outcomes, t)})`);
    }
  });
}
