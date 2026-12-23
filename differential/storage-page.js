// In the page: runs the steps of one phase against a real database, and gives what each step returned and the whole database after it.
globalThis.runPhase = async ({ name, steps, leaveOpen }) => {
  const P = (r) => new Promise((ok, no) => { r.onsuccess = () => ok(r.result); r.onerror = (e) => { e.preventDefault(); e.stopPropagation(); no(r.error); }; });
  const timeout = (p, what, ms = 12000) => Promise.race([p, new Promise((r) => setTimeout(() => r("HUNG " + what), ms))]);
  const rangeOf = (r) => (r === null ? undefined : r.length === 1 ? S.key(r[0]) : IDBKeyRange.bound(S.key(r[0]), S.key(r[1]), r[2], r[3]));
  let db, held = []; const out = [];
  const reopen = async () => { db = await P(indexedDB.open(name)); };
  const ended = (tx) => new Promise((r) => { tx.oncomplete = () => r("complete"); tx.onabort = () => r("abort " + (tx.error?.name ?? null)); });
  function place(tx, op) { // Places one operation now. Gives a promise for its result.
    const [k, sn, ...a] = op;
    try {
      if (k === "createStore") { tx.db.createObjectStore(sn, a[0]); return "ok"; } if (k === "deleteStore") { tx.db.deleteObjectStore(sn); return "ok"; }
      if (k === "createIndex") { tx.objectStore(sn).createIndex(a[0], a[1], a[2]); return "ok"; } if (k === "deleteIndex") { tx.objectStore(sn).deleteIndex(a[0]); return "ok"; }
      if (k === "renameStore") { tx.objectStore(sn).name = a[0]; return "ok"; } if (k === "renameIndex") { tx.objectStore(sn).index(a[0]).name = a[1]; return "ok"; }
      const st = tx.objectStore(sn), src = (i) => (i === null ? st : st.index(i));
      if (k === "put" || k === "add") { const v = S.value(a[1]), r = a[0] === null ? st[k](v) : st[k](v, S.key(a[0])); v.a = v.b = 12345; if (v.big instanceof ArrayBuffer && v.big.byteLength) new Uint8Array(v.big)[0] ^= 255; return P(r).then(S.showKey); }
      if (k === "get") return P(src(a[0]).get(rangeOf(a[1]))).then((v) => () => S.show(v)); if (k === "getKey") return P(src(a[0]).getKey(rangeOf(a[1]))).then(S.showKey);
      if (k === "delete") return P(st.delete(rangeOf(a[0]))).then(String); if (k === "clear") return P(st.clear()).then(String); if (k === "count") return P(src(a[0]).count(rangeOf(a[1]))).then(String);
      if (k === "getAll") return P(src(a[0]).getAll(rangeOf(a[1]), a[2])).then((v) => () => S.show(v)); if (k === "getAllKeys") return P(src(a[0]).getAllKeys(rangeOf(a[1]), a[2])).then((v) => v.map(S.showKey).join());
      if (k === "copy") return new Promise((ok, no) => { const r = st.get(S.key(a[0])); r.onerror = () => no(r.error); r.onsuccess = () => { if (r.result === undefined) return ok("none"); const v = r.result; let p; try { p = a[1] === null ? st.put(v) : st.put(v, S.key(a[1])); } catch (e) { return no(e); } P(p).then((x) => ok(S.showKey(x)), no); }; });
      if (k === "hold") return P(st.get(S.key(a[0]))).then((v) => { held.push(v?.big); return "held"; });
      if (k === "putHeld") { let x = held[a[2]]; if (a[3] && x instanceof Blob) x = x.slice(1, x.size >> 1, "s/l"); const v = S.value(a[1]); v.big = x; return P(a[0] === null ? st.put(v) : st.put(v, S.key(a[0]))).then(S.showKey); }
      if (k === "walk") return new Promise((ok, no) => { const [dir, act, seed] = a, seen = [], r = st.openCursor(null, dir); let i = 0; r.onerror = (e) => { e.preventDefault(); no(r.error); };
        r.onsuccess = () => { try { const c = r.result; if (!c) return ok(async () => (await Promise.all(seen.map((f) => f()))).join(" ")); const key = c.key, v = c.value; seen.push(async () => S.showKey(key) + "=" + (await S.show(v)));
          if (act && i++ % 2 === 0) { const q = act === "delete" ? c.delete() : c.update({ ...v, big: S.big(["text", act === "grow" ? 70000 : 10, seed + i, "noise"]) }); q.onerror = (e) => { e.preventDefault(); e.stopPropagation(); seen.push(() => "!" + q.error.name); }; } c.continue(); } catch (e) { no(e); } }; });
      throw new Error("unknown op " + k);
    } catch (e) { return "!" + e.name; }
  }
  // An operation made of several requests runs alone, so that its result doesn't depend on timing.
  const alone = (op) => op[0] === "walk" || op[0] === "copy" || op[0] === "putHeld" || op[0] === "hold";
  async function runOps(tx, ops, together, commit) { const res = []; for (const op of ops) { if (alone(op)) await Promise.all(res); let r = place(tx, op); if (r?.then) { r = r.then((x) => x, (e) => "!" + (e?.name ?? e)); if (!together || alone(op)) await r; } res.push(r); }
    if (commit) try { tx.commit(); } catch (e) { res.push("!commit " + e.name); } return Promise.all(res); }
  const say = (res) => Promise.all(res.map((x) => (typeof x === "function" ? x() : x)));
  async function dump() {
    const names = [...db.objectStoreNames], o = [`v${db.version}`]; if (!names.length) return o;
    const tx = db.transaction(names);
    await Promise.all(names.map(async (n, at) => { const st = tx.objectStore(n);
      const ixs = [...st.indexNames].map((i) => st.index(i)), all = [P(st.getAllKeys()), P(st.getAll()), P(st.count()), ...ixs.map((ix) => new Promise((ok, no) => { const e = [], r = ix.openKeyCursor(); r.onerror = () => no(r.error); r.onsuccess = () => { const c = r.result; if (!c) return ok(e); e.push(S.showKey(c.key) + "/" + S.showKey(c.primaryKey)); c.continue(); }; })), ...ixs.map((ix) => P(ix.count()))];
      const [ks, vs, n0, ...rest] = await Promise.all(all.map((p) => p.catch((e) => { throw new Error("reading " + n + ": " + e.name + " " + e.message); }))); const lines = [`${n} ${JSON.stringify(st.keyPath)} ${st.autoIncrement} #${n0}`];
      for (let i = 0; i < ks.length; i++) lines.push(`  ${S.showKey(ks[i])} = ${await S.show(vs[i])}`); if (vs.length !== ks.length) lines.push("  VALUES " + vs.length);
      ixs.forEach((ix, i) => lines.push(`  .${ix.name} ${JSON.stringify(ix.keyPath)} ${ix.unique} ${ix.multiEntry} #${rest[ixs.length + i]}: ${rest[i].join(" ")}`)); o[at + 1] = lines.join("\n"); }));
    return o;
  }
  const one = async (step) => {
    let res = [], end = ""; const nHeld = held.length;
    if (step.k === "up") {
      const r = indexedDB.open(name, db.version + 1); db.close(); let ops;
      r.onupgradeneeded = () => { const tx = r.transaction, t = r.result; tx.onabort = () => (end = "abort"); const rr = runOps(tx, step.ops, step.together); ops = rr.then((x) => { if (step.end === "abort") { try { tx.abort(); } catch (e) {} } return x; }); if (step.end === "abortnow") tx.abort(); };
      try { db = await P(r); end = "complete"; } catch (e) { end = "abort"; } res = (await ops) ?? []; if (end === "abort") { await reopen(); if (step.end !== "abort") res = []; }
    } else if (step.k === "tx") {
      const names = step.stores.filter((s) => db.objectStoreNames.contains(s)); if (!names.length) return ["nostores"];
      const tx = db.transaction(names, step.mode, step.durability && { durability: step.durability }), e = ended(tx), r = runOps(tx, step.ops, step.together, step.end === "commit");
      if (step.end === "abortnow") tx.abort(); if (step.end === "abort") { res = await r; try { tx.abort(); } catch { res.push("abort threw"); } }
      end = await e; res = await r; if (step.end === "abortnow") res = [];
    } else if (step.k === "held") { for (const v of held) res.push(await S.show(v)); }
    else if (step.k === "deldb") { db.close(); await P(indexedDB.deleteDatabase(name)); await reopen(); end = "deleted"; }
    else if (step.k === "reopen") { db.close(); await reopen(); }
    if (end.startsWith("abort") && !res.length) held.length = nHeld; // Values held by a transaction whose results aren't compared.
    return [end, ...(await say(res))];
  };
  try { const r = await timeout(reopen(), "open"); if (r) return [[r]]; } catch (e) { return [["OPEN FAILED " + e.name + " " + e.message]]; }
  const safe = async (f, what) => { try { return await timeout(f(), what); } catch (e) { return ["ERROR " + what + ": " + (e?.name ?? "") + " " + (e?.message ?? e)]; } };
  out.push([["start"], await safe(dump, "dump")]);
  for (const s of steps) out.push([await safe(() => one(s), "step"), await safe(dump, "dump")]);
  db.close(); return out;
};
