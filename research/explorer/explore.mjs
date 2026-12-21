// Exhaustive interleaving explorer for ONE IndexedDB transaction, transcribed step by step from
// w3c/IndexedDB index.bs (30 Oct 2026): "commit a transaction", "abort a transaction",
// "asynchronously execute a request", "fire a success/error event", "cleanup Indexed Database
// transactions", and "start" from the transaction lifetime. "In parallel" steps interleave with
// every main-thread step. Nothing here is proved; it is a bounded search over tiny scripts.
//
// Deliberate modelling choices:
//  - HTML runs "cleanup Indexed Database transactions" in the microtask checkpoint at end of task/callback.
//  - Tasks on the database task source run FIFO.
//  - `prose`: also apply the lifetime section's "must attempt to commit an inactive transaction when all
//    requests ... have completed", which no numbered algorithm performs for an empty transaction.
//  - `fix489`: cleanup only deactivates a transaction that is still active.
//  - `fixRace`: an error event aborts the transaction if it was already committing when the event fired, or if
//    the handlers called commit() without preventDefault(). (A first version aborted whenever the state was
//    committing AFTER dispatch, which breaks the WPT test in scenario G.)

const clone = (s) => structuredClone(s);

function mainStep(s, opt) {              // run one main-thread instruction
  const i = s.main.shift();
  const T = s.tx;
  switch (i.k) {
    case "put": {                          // i.dup => operation yields ConstraintError
      if (T.state !== "active") { s.log.push(`${i.id}:throws`); break; }
      T.list.push(i.id); s.req[i.id] = { ...i, processed: false, pc: 0 };
      if (i.late) s.log.push(`${i.id}:accepted`);
      break;
    }
    case "commit": if (T.state !== "active") s.log.push("commit():throws"); else startCommit(s); break;
    case "microtask": if (T.cleanup) { if (!opt.fix489 || T.state === "active") T.state = "inactive"; T.cleanup = false; } break;
    case "start": T.started = true; break;
    case "deliver": {                      // the task queued by "asynchronously execute a request"
      const r = s.req[i.id];
      T.list = T.list.filter((x) => x !== i.id);
      r.wasCommitting = T.state === "committing";
      if (T.state === "inactive") T.state = "active";
      s.main.unshift(...(r.dup ? r.onerror ?? [] : r.onsuccess ?? []), { k: "microtask" }, { k: "after", id: i.id });
      break;
    }
    case "after": {                        // tail of "fire a success event" / "fire an error event"
      const r = s.req[i.id];
      if (T.state === "active") {
        T.state = "inactive";
        if (r.dup && !r.preventDefault) { abort(s); break; }
        if (T.list.length === 0) startCommit(s);
      } else if (opt.fixRace && T.state === "committing" && r.dup && (r.wasCommitting || !r.preventDefault)) abort(s);
      break;
    }
    case "abortReq": break;                // error event on a request of an aborted transaction
    case "complete": T.state = "finished"; s.out = "complete"; break;
    case "abortEvt": s.out = "abort"; break;
  }
}
function startCommit(s) { s.tx.state = "committing"; s.commits.push({ pc: 0 }); }
function abort(s) {
  const T = s.tx; if (T.state === "finished") return;
  T.state = "finished";
  for (const id of T.list) { s.req[id].processed = true; s.req[id].pc = 9; s.tasks.push([{ k: "abortReq", id }]); }
  s.tasks.push([{ k: "abortEvt" }]);
}
function successors(s, opt) {
  const out = [], T = s.tx, push = (f) => { const n = clone(s); f(n); out.push(n); };
  if (s.main.length) push((n) => mainStep(n, opt));
  else if (s.tasks.length) push((n) => { n.main = n.tasks.shift(); });
  // "Wait until request is the first item in the request list that is not processed" (and tx started)
  const first = T.list.find((id) => !s.req[id].processed);
  if (T.started && first !== undefined && T.state !== "finished") {
    const r = s.req[first];
    if (r.pc === 0) push((n) => { n.req[first].pc = 1; });           // perform the operation
    else if (r.pc === 1) push((n) => {
      if (r.dup && n.tx.state === "committing") return abort(n);      // error while committing => abort
      n.req[first].processed = true; n.req[first].pc = 9; n.tasks.push([{ k: "deliver", id: first }]);
    });
  }
  s.commits.forEach((c, j) => {
    if (c.pc === 0 && T.started && T.list.every((id) => s.req[id].processed)) push((n) => {
      n.commits[j].pc = 9; if (n.tx.state === "committing") n.commits[j].pc = 1; });
    if (c.pc === 1) push((n) => { n.commits[j].pc = 9; if (n.tx.state !== "finished") n.tasks.push([{ k: "complete" }]); });
  });
  if (opt.prose && T.started && T.state === "inactive" && !T.list.length && !s.main.length && !s.tasks.length)
    push((n) => startCommit(n));
  return out;
}
export function outcomes(script, opt) {
  const init = { tx: { state: "active", cleanup: true, started: false, list: [] }, req: {}, commits: [],
    main: [...script, { k: "microtask" }], tasks: [[{ k: "start" }]], out: null, log: [] };
  const seen = new Set(), res = new Set(), stack = [init];
  while (stack.length) {
    const s = stack.pop(), key = JSON.stringify(s);
    if (seen.has(key)) continue; seen.add(key);
    const next = successors(s, opt);
    if (!next.length) res.add([s.out ?? "NEVER FINISHES", ...s.log].join(" "));
    stack.push(...next);
  }
  return { states: seen.size, res: [...res].sort() };
}

const ok = (id, x = {}) => ({ k: "put", id, ...x }), dup = (id, x = {}) => ok(id, { dup: true, ...x }), commit = { k: "commit" };
const scenarios = {
  "A  WPT: put; add(dup); commit()           want: abort": [ok("p"), dup("d"), commit],
  "B  A + preventDefault on the error        want: abort": [ok("p"), dup("d", { preventDefault: true }), commit],
  "C  commit() on an empty transaction    want: complete": [commit],
  "D  no requests, no commit()            want: complete": [],
  "E  WPT: put(onsuccess: put2); commit()  want: complete p2:throws": [ok("p", { onsuccess: [ok("p2", { late: true })] }), commit],
  "F  put(onsuccess: add(dup); commit())     want: abort": [ok("p", { onsuccess: [dup("d"), commit] })],
  "G  WPT: add(dup, onerror: preventDefault, commit()) want: complete": [ok("p"), dup("d", { preventDefault: true, onerror: [commit] })],
  "H  add(dup, onerror: commit())            want: abort?": [ok("p"), dup("d", { onerror: [commit] })],
};
for (const [label, opt] of [["LITERAL algorithms", {}], ["+ lifetime prose", { prose: true }],
  ["+ prose + fix #489", { prose: true, fix489: true }], ["+ prose + fix #489 + error-while-committing aborts", { prose: true, fix489: true, fixRace: true }]]) {
  console.log(`\n== ${label}`);
  for (const [name, script] of Object.entries(scenarios)) {
    const r = outcomes(script, opt);
    console.log(`${name.padEnd(66)} => { ${r.res.join(" | ")} }  (${r.states} states)`);
  }
}
