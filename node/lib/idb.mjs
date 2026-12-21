// The IndexedDB interfaces. Every decision about the database comes from the Lean engine: a method converts its
// arguments, sends a command, and wraps the answer. The order of those is the spec's, because conversions can run script.
import * as E from "./engine.mjs";
import { Event, EventTarget, Target, dispatch, expose, handlers, need, setSlot, slot, slotIf } from "./events.mjs";
import { types } from "node:util";
const { command, error } = E;

// ---- Values and key paths, which Lean knows only by number.
const values = new Map(), injectAt = new Map(); let nextValue = 1, sweepAt = 4096;
const store = (v) => { values.set(nextValue, v); return nextValue++; };
const load = (n) => structuredClone(values.get(n));
const paths = [null], pathNumbers = new Map();
function pathNumber(p) {
  if (p === null) return 0;
  const k = JSON.stringify(p); if (!pathNumbers.has(k)) pathNumbers.set(k, paths.push(p) - 1);
  return pathNumbers.get(k);
}
const PATH_KIND = (p) => (p === null ? 0 : !E.isValidKeyPath(p) ? 4 : p === "" ? 1 : typeof p === "string" ? 2 : 3);

// ---- Web IDL conversions.
const string = (x) => `${x}`;
const strings = (x) => (typeof x === "object" && x !== null && typeof x[Symbol.iterator] === "function" ? Array.from(x, string) : string(x));
function dictionary(x) { if (x === undefined || x === null) return {}; if (typeof x !== "object" && typeof x !== "function") throw new TypeError("Not a dictionary"); return x; }
function enforceRange(x, max) { const n = Math.trunc(Number(x)); if (!Number.isFinite(n) || n < 0 || n > max) throw new TypeError("Value is out of range"); return n + 0; }
const oneOf = (x, names, dflt) => { if (x === undefined) return dflt; x = string(x); if (!names.includes(x)) throw new TypeError(`"${x}" is not one of ${names.join(", ")}`); return x; };
const DIRECTIONS = ["next", "nextunique", "prev", "prevunique"], MODES = ["readonly", "readwrite", "versionchange"];

const TOKEN = Symbol();
const guard = (args) => { if (args[0] !== TOKEN) throw new TypeError("Illegal constructor"); };
/** Creates the object that script sees for an internal state. */
const wrap = (Class, state) => { const o = new Class(TOKEN); state.object = o; setSlot(o, state); return o; };

const key = (x) => { const k = E.toKey(x); if (!E.isKey(k)) throw error("DataError", "The value is not a valid key"); return k; };
function range(x, nullDisallowed) { // "Convert a value to a key range"
  const r = slotIf(x, RangeState); if (r) return r;
  if (x === undefined || x === null) { if (nullDisallowed) throw error("DataError", "No key or range was given"); return null; }
  const k = key(x); return { lower: k, upper: k, lowerOpen: false, upperOpen: false };
}

// "StructuredSerializeForStorage" differs from "StructuredSerialize" in refusing shared memory.
function refuseShared(x, seen = new Set()) {
  if (typeof x !== "object" || x === null || seen.has(x)) return; seen.add(x);
  if (types.isSharedArrayBuffer(ArrayBuffer.isView(x) ? x.buffer : x)) throw error("DataCloneError", "Shared memory can't be stored");
  if (ArrayBuffer.isView(x)) return;
  if (types.isMap(x)) for (const [k, v] of x) { refuseShared(k, seen); refuseShared(v, seen); }
  else if (types.isSet(x)) for (const v of x) refuseShared(v, seen);
  for (const k of Object.keys(x)) refuseShared(x[k], seen);
}
function clone(tx, value) { // The text leaves the transaction inactive if this throws; browsers don't (w3c/IndexedDB#490).
  command(16).u32(tx.id).u8(1).send();
  try { const c = structuredClone(value); refuseShared(c); return c; } finally { command(16).u32(tx.id).u8(0).send(); }
}

// ---- Tasks. One per turn of Node's event loop, so that its microtasks run in between.
const requests = new Map(), transactions = new Map(), connections = new Map(), promises = new Map();
let scheduled = false;
const kick = () => { if (!scheduled) { scheduled = true; setImmediate(pump); } };
const cleanup = () => { command(31).send(); };

/** Lets the engine work until it has a task for script, or nothing more to do. */
function step(tasks) {
  for (;;) { const m = command(28).u8(tasks).send(), tag = m.u8(); if (tag !== 1) return [tag, m]; answer(m); }
}
function pump() {
  const [tag, m] = step(true);
  if (tag === 0) { scheduled = false; collect(); return; }
  try {
    const outcome = TASKS[tag](m) ?? { threw: false, canceled: false };
    const aborted = command(30).u8(outcome.threw).u8(outcome.canceled).send().opt(() => 1);
    if (aborted) outcome.abortedBy?.();
    step(false);   // now, not in the next turn: a timer could come first, and would change what the engine sees
  } finally { setImmediate(pump); }
}

function collect() {
  if (values.size < sweepAt) return;
  const r = command(37).send(); if (!r.u8()) return;
  const live = new Set(r.list(() => r.u32())); for (const n of values.keys()) if (!live.has(n)) { values.delete(n); injectAt.delete(n); }
  sweepAt = Math.max(4096, 2 * values.size);
}

/** Lean asks what the key paths give for one or more values, after putting a generated key into the value. */
function answer(m) {
  const numbers = m.list(() => m.u32()), hasKey = m.u8(), generated = hasKey ? m.key() : undefined;
  const asked = m.list(() => [paths[m.u32()], m.u8()]);
  if (hasKey) E.inject(values.get(numbers[0]), injectAt.get(numbers[0]), generated);
  const c = command(29).u32(numbers[0]).u32(numbers.length * asked.length);
  for (const n of numbers) for (const [path, multi] of asked) E.writeIndexKey(c, E.evaluateKeyPath(values.get(n), path), multi);
  c.send();
}

const fire = (target, type, init, Class = Event) => dispatch(target, new Class(type, init), cleanup);
const versions = (m) => ({ oldVersion: m.u64(), newVersion: m.opt(() => m.u64()) });
function settle(request, result, err) { request.done = true; request.result = result; request.error = err; }

const TASKS = {
  2: (m) => { // success
    const r = take(m.u32()); settle(r, r.read(m), null); return fire(r, "success");
  },
  3: (m) => { // error
    const r = take(m.u32()), err = error(m.ascii(), "The request failed");
    settle(r, undefined, err);
    // The transaction's error, if it aborts because of this request, is the same object.
    const tx = r.transaction; if (err.name !== "AbortError") tx.failure ??= err;
    const outcome = fire(r, "error", { bubbles: true, cancelable: true });
    return { ...outcome, abortedBy: () => { tx.error = outcome.threw ? error("AbortError", "An event listener threw") : err; } };
  },
  4: (m) => { // complete
    const tx = end(m.u32()); const o = fire(tx, "complete");
    if (tx.openRequest) tx.openRequest.transaction = null;
    return o;
  },
  5: (m) => { // abort
    const tx = end(m.u32()), name = m.opt(() => m.ascii());
    if (name) tx.error ??= tx.failure?.name === name ? tx.failure : error(name, "The transaction was aborted");
    const o = fire(tx, "abort", { bubbles: true }), r = tx.openRequest;
    if (r) Object.assign(r, { transaction: null, result: undefined, done: false });
    return o;
  },
  6: (m) => { // upgradeneeded
    const r = requests.get(m.u32()), c = connect(m.u32(), r), id = m.u32(), oldVersion = m.u64(), newVersion = m.u64();
    const tx = new TransactionState(id, c, "versionchange", "default"); tx.openRequest = r; c.upgrade = tx;
    wrap(IDBTransaction, tx); transactions.set(id, tx);
    settle(r, c.object, null); r.transaction = tx;
    return fire(r, "upgradeneeded", { oldVersion, newVersion }, IDBVersionChangeEvent);
  },
  7: (m) => { const c = connections.get(m.u32()); return c && fire(c, "versionchange", versions(m), IDBVersionChangeEvent); },
  8: (m) => fire(requests.get(m.u32()), "blocked", versions(m), IDBVersionChangeEvent),
  9: (m) => { // opened
    const r = take(m.u32()), c = connect(m.u32(), r); c.opened = true; if (c.closed) connections.delete(c.id);
    settle(r, c.object, null); return fire(r, "success");
  },
  10: (m) => { const r = take(m.u32()); if (r.connection) connections.delete(r.connection.id); settle(r, undefined, error(m.ascii(), "The database was not opened")); return fire(r, "error", { bubbles: true, cancelable: true }); },
  11: (m) => { const r = take(m.u32()); settle(r, undefined, null); return fire(r, "success", { oldVersion: m.u64(), newVersion: null }, IDBVersionChangeEvent); },
  12: (m) => { const id = m.u32(); promises.get(id)(m.list(() => ({ name: m.str(), version: m.u64() }))); promises.delete(id); },
};
const take = (id) => { const r = requests.get(id); requests.delete(id); return r; };
function connect(id, request) {
  let c = connections.get(id);
  if (!c) { c = new ConnectionState(id, request.name); wrap(IDBDatabase, c); connections.set(id, c); c.refresh(); request.connection = c; }
  return c;
}
/** The transaction is over: keep what Lean last said about its stores. */
function end(id) {
  const tx = transactions.get(id); transactions.delete(id);
  if (tx.connection.upgrade === tx) { tx.stores = tx.view(); tx.connection.refresh(); tx.connection.upgrade = null; }
  tx.over = true; return tx;
}
const readStores = (m) => m.list(() => ({
  id: m.u32(), name: m.str(), path: m.u32(), auto: !!m.u8(), deleted: !!m.u8(),
  indexes: m.list(() => ({ id: m.u32(), name: m.str(), path: m.u32(), unique: !!m.u8(), multi: !!m.u8(), deleted: !!m.u8() })),
}));

// ---- Internal state of the objects.
// Fields are declared, because assigning a new one would run setters that a test (or a page) put on Object.prototype.
class RequestState extends Target { name; read; connection; done = false; result = undefined; error = null; source = null; transaction = null; get parent() { return this.source ? this.transaction : null; } }
class ConnectionState extends Target {
  id; name; version; stores; upgrade = null; opened = false; closed = false;
  constructor(id, name) { super(); this.id = id; this.name = name; }
  refresh() { const m = command(32).u32(this.id).send(); this.version = m.u64(); this.stores = readStores(m); }
  current() { if (this.upgrade) this.refresh(); return this; }
}
class TransactionState extends Target {
  id; connection; mode; durability; stores; error = null; failure = null; over = false; openRequest = null; handles = new Map();
  constructor(id, connection, mode, durability) { super(); Object.assign(this, { id, connection, mode, durability }); }
  get parent() { return this.connection; }
  view() { return this.mode === "versionchange" && !this.over ? readStores(command(33).u32(this.id).send()) : this.stores; }
}
class StoreState { object; id; tx; path; indexes = new Map(); index = null; constructor(id, tx) { this.id = id; this.tx = tx; } meta() { return this.tx.view().find((s) => s.id === this.id); } get store() { return this; } }
class IndexState { object; index; store; tx; path; constructor(id, store) { this.index = id; this.store = store; this.tx = store.tx; } meta() { return this.store.meta().indexes.find((i) => i.id === this.index); } }
class RangeState { object; lower; upper; lowerOpen; upperOpen; constructor(r) { Object.assign(this, r); } }
class CursorState { object; id; source; direction; keyOnly; request; key = undefined; primaryKey = undefined; value = undefined; }
class RecordState { object; key; primaryKey; value; }
class Factory { object; }

const source = (c, s) => c.u32(s.tx.id).u32(s.store.id).opt(s.index, (i) => c.u32(i));
/** Checks that come before the arguments are converted. */
const check = (s, write = false) => { source(command(14), s).u8(write).send(); };
/** Registers the request that Lean made. `read` turns the answer into its result. */
function placed(id, source, tx, read, state = null) {
  const r = state ?? new RequestState(); r.read = read; r.done = false;
  if (!state) { r.source = source; r.transaction = tx; wrap(IDBRequest, r); }
  requests.set(id, r); kick(); return r;
}
const READ = {
  nothing: () => undefined,
  value: (m) => (m.u8() ? load(m.u32()) : undefined),
  key: (m) => (m.u8() ? m.key() : undefined),
  count: (m) => (m.u8(), m.u32()),
  record: (m) => ({ key: m.key(), primaryKey: m.key(), value: m.u32() }),
  values: (m) => (m.u8(), m.list(() => load(READ.record(m).value))),
  keys: (m) => (m.u8(), m.list(() => READ.record(m).primaryKey)),
  records: (m) => (m.u8(), m.list(() => { const s = Object.assign(new RecordState(), READ.record(m)); s.value = load(s.value); return wrap(IDBRecord, s); })),
};
function operation(s, kind, r, read, finish = () => {}) {
  const c = source(command(17), s).u8(kind).range(r); finish(c); return placed(c.send().u32(), s.object, s.tx, read).object;
}
function getAll(s, options, count, read, onlyOptions) { // "Create a request to retrieve multiple items"
  check(s);
  let r, direction = "next";
  // "Is a potentially valid key range"
  if (!onlyOptions && (slotIf(options, RangeState) || E.toKey(options) !== E.INVALID_TYPE)) r = range(options);
  else {
    if (!onlyOptions) options = getAllOptions(options);
    r = range(options.query); direction = options.direction; count = options.count ?? (literal ? undefined : count);
  }
  return operation(s, 3, r, read, (c) => c.u32(count ?? 0).u8(DIRECTIONS.indexOf(direction)));
}
let literal = false;
function getAllOptions(x) {
  const d = dictionary(x), count = d.count; const o = { count: count === undefined ? undefined : enforceRange(count, 2 ** 32 - 1) };
  o.direction = oneOf(d.direction, DIRECTIONS, "next"); o.query = d.query ?? null; return o;
}
const optionalCount = (args) => (args[1] === undefined ? undefined : enforceRange(args[1], 2 ** 32 - 1));

function openCursor(s, query, direction, keyOnly) {
  direction = oneOf(direction, DIRECTIONS, "next"); check(s);
  const m = source(command(19), s).range(range(query)).u8(DIRECTIONS.indexOf(direction)).u8(keyOnly).send();
  const state = Object.assign(new CursorState(), { source: s, direction, keyOnly }), id = m.u32(); state.id = m.u32();
  const r = placed(id, s.object, s.tx, (m) => {
    if (!m.u8()) { // Past the end. A store's cursor keeps its position, and with that its primary key.
      state.key = state.value = undefined; if (s.index !== null) state.primaryKey = undefined;
      return null;
    }
    const { key, primaryKey, value } = READ.record(m);
    Object.assign(state, { key, primaryKey, value: keyOnly ? undefined : load(value) });
    return state.object ?? wrap(keyOnly ? IDBCursor : IDBCursorWithValue, state);
  });
  state.request = r; return r.object;
}

/** What a store's key path finds in a value that is about to be stored, for `KeyArg` in Lean. */
function writeKeyArg(c, value, path) {
  const found = E.evaluateKeyPath(value, path);
  if (found === E.FAILURE) return c.u8(typeof path === "string" && E.canInject(value, path) ? 3 : 4);
  const k = E.toKey(found); return E.isKey(k) ? c.u8(1).key(k) : c.u8(2);
}
/** Stores a clone and makes the request; the clone is forgotten if Lean refuses. */
function storing(value, path, send) {
  const n = store(value); if (typeof path === "string") injectAt.set(n, path);
  try { return send(n); } catch (e) { values.delete(n); throw e; } finally { if (!values.has(n)) injectAt.delete(n); }
}
function put(s, value, args, add) {
  const given = args[1] !== undefined;
  command(15).u32(s.tx.id).u32(s.id).u8(given).send();
  const k = given ? key(args[1]) : null, copy = clone(s.tx, value), path = paths[s.meta().path];
  return storing(copy, path, (n) => {
    const c = command(18).u32(s.tx.id).u32(s.id).u8(add).u32(n);
    if (path !== null) writeKeyArg(c, copy, path); else c.opt(k, (k) => c.key(k));
    return placed(c.send().u32(), s.object, s.tx, READ.key).object;
  });
}

// ---- Interfaces.
export class DOMStringList {
  constructor() { guard(arguments); }
  get length() { return slot(this, Array).length; }
  item(i) { need(arguments, 1, "item"); return slot(this, Array)[i >>> 0] ?? null; }
  contains(s) { need(arguments, 1, "contains"); return slot(this, Array).includes(string(s)); }
}
Object.defineProperty(DOMStringList.prototype, Symbol.iterator, { value: Array.prototype[Symbol.iterator], writable: true, configurable: true });
function names(list) { // Lean has sorted them.
  const o = new DOMStringList(TOKEN); setSlot(o, list);
  list.forEach((value, i) => Object.defineProperty(o, i, { value, enumerable: true, configurable: true })); return o;
}
const liveNames = (xs) => names(xs.filter((x) => !x.deleted).map((x) => x.name));

export class IDBRequest extends EventTarget {
  constructor() { guard(arguments); super(); }
  get result() { const r = slot(this, RequestState); if (!r.done) throw error("InvalidStateError", "The request is pending"); return r.result; }
  get error() { const r = slot(this, RequestState); if (!r.done) throw error("InvalidStateError", "The request is pending"); return r.error; }
  get source() { return slot(this, RequestState).source; }
  get transaction() { return slot(this, RequestState).transaction?.object ?? null; }
  get readyState() { return slot(this, RequestState).done ? "done" : "pending"; }
}
handlers(IDBRequest, ["success", "error"]);
export class IDBOpenDBRequest extends IDBRequest { constructor() { guard(arguments); super(TOKEN); } }
handlers(IDBOpenDBRequest, ["blocked", "upgradeneeded"]);

const eventVersions = new WeakMap();
export class IDBVersionChangeEvent extends Event {
  constructor(type, init = {}) {
    need(arguments, 1, "IDBVersionChangeEvent"); super(type, init);
    const v = init?.newVersion, o = init?.oldVersion, integer = (x) => { let n = Math.trunc(Number(x)); return !Number.isFinite(n) ? 0 : (n %= 2 ** 64) < 0 ? n + 2 ** 64 : n + 0; };
    eventVersions.set(this, { old: o === undefined ? 0 : integer(o), new: v === undefined || v === null ? null : integer(v) });
  }
  get oldVersion() { return version(this).old; }
  get newVersion() { return version(this).new; }
}
const version = (e) => { const v = eventVersions.get(e); if (!v) throw new TypeError("Illegal invocation"); return v; };

function openRequest(name, send) {
  const r = new RequestState(); r.name = name; wrap(IDBOpenDBRequest, r); requests.set(send.send().u32(), r); kick(); return r.object;
}
export class IDBFactory {
  constructor() { guard(arguments); }
  open(name, version = undefined) {
    slot(this, Factory); need(arguments, 1, "open"); name = string(name);
    if (version !== undefined && (version = enforceRange(version, Number.MAX_SAFE_INTEGER)) === 0) throw new TypeError("The version can't be 0");
    const c = command(1).str(name); return openRequest(name, c.opt(version, (v) => c.u64(v)));
  }
  deleteDatabase(name) { slot(this, Factory); need(arguments, 1, "deleteDatabase"); name = string(name); return openRequest(name, command(2).str(name)); }
  async databases() { slot(this, Factory); const id = command(3).send().u32(); kick(); return new Promise((ok) => promises.set(id, ok)); }
  cmp(first, second) { slot(this, Factory); need(arguments, 2, "cmp"); const a = key(first), b = key(second); return command(34).key(a).key(b).send().u8() - 1; }
}

export class IDBDatabase extends EventTarget {
  constructor() { guard(arguments); super(); }
  get name() { return slot(this, ConnectionState).name; }
  get version() { return slot(this, ConnectionState).current().version; }
  get objectStoreNames() { return liveNames(slot(this, ConnectionState).current().stores); }
  transaction(storeNames, mode = "readonly", options = {}) {
    const c = slot(this, ConnectionState); need(arguments, 1, "transaction");
    storeNames = [strings(storeNames)].flat(); mode = oneOf(mode, MODES, "readonly");
    const durability = oneOf(dictionary(options).durability, ["default", "strict", "relaxed"], "default");
    const w = command(5).u32(c.id).u8(MODES.indexOf(mode)).u32(storeNames.length); for (const n of storeNames) w.str(n);
    const m = w.send(), tx = new TransactionState(m.u32(), c, mode, durability); tx.stores = readStores(m);
    transactions.set(tx.id, tx); kick();
    // HTML cleans up at the end of the microtask checkpoint; a tick that is queued by a microtask runs right after it.
    queueMicrotask(() => process.nextTick(cleanup));
    return wrap(IDBTransaction, tx);
  }
  close() { const c = slot(this, ConnectionState); command(4).u32(c.id).send(); c.closed = true; if (c.opened) connections.delete(c.id); kick(); }
  createObjectStore(name, options = {}) {
    const c = slot(this, ConnectionState); need(arguments, 1, "createObjectStore"); name = string(name);
    const d = dictionary(options), auto = !!d.autoIncrement; let path = d.keyPath; path = path === undefined || path === null ? null : strings(path);
    const id = command(6).u32(c.id).str(name).u32(pathNumber(path)).u8(PATH_KIND(path)).u8(auto).send().u32();
    return storeObject(c.upgrade, id);
  }
  deleteObjectStore(name) { const c = slot(this, ConnectionState); need(arguments, 1, "deleteObjectStore"); command(7).u32(c.id).str(string(name)).send(); kick(); }
}
handlers(IDBDatabase, ["abort", "close", "error", "versionchange"]);

function storeObject(tx, id) {
  if (!tx.handles.has(id)) { const s = new StoreState(id, tx); wrap(IDBObjectStore, s); tx.handles.set(id, s); }
  return tx.handles.get(id).object;
}
function indexObject(s, id) {
  if (!s.indexes.has(id)) { const i = new IndexState(id, s); wrap(IDBIndex, i); s.indexes.set(id, i); }
  return s.indexes.get(id).object;
}
const keyPathOf = (s) => (s.path ??= [structuredClone(paths[s.meta().path])])[0];

export class IDBTransaction extends EventTarget {
  constructor() { guard(arguments); super(); }
  get objectStoreNames() { const t = slot(this, TransactionState); return liveNames(t.mode === "versionchange" ? t.connection.current().stores : t.stores); }
  get mode() { return slot(this, TransactionState).mode; }
  get durability() { return slot(this, TransactionState).durability; }
  get db() { return slot(this, TransactionState).connection.object; }
  get error() { return slot(this, TransactionState).error; }
  objectStore(name) { const t = slot(this, TransactionState); need(arguments, 1, "objectStore"); return storeObject(t, command(12).u32(t.id).str(string(name)).send().u32()); }
  commit() { command(26).u32(slot(this, TransactionState).id).send(); kick(); }
  abort() { command(27).u32(slot(this, TransactionState).id).send(); kick(); }
}
handlers(IDBTransaction, ["abort", "complete", "error"]);

export class IDBObjectStore {
  constructor() { guard(arguments); }
  get name() { return slot(this, StoreState).meta().name; }
  set name(v) { const s = slot(this, StoreState); command(10).u32(s.tx.id).u32(s.id).str(string(v)).send(); }
  get keyPath() { return keyPathOf(slot(this, StoreState)); }
  get indexNames() { return liveNames(slot(this, StoreState).meta().indexes); }
  get transaction() { return slot(this, StoreState).tx.object; }
  get autoIncrement() { return slot(this, StoreState).meta().auto; }
  put(value, key = undefined) { const s = slot(this, StoreState); need(arguments, 1, "put"); return put(s, value, arguments, false); }
  add(value, key = undefined) { const s = slot(this, StoreState); need(arguments, 1, "add"); return put(s, value, arguments, true); }
  delete(query) { const s = slot(this, StoreState); need(arguments, 1, "delete"); check(s, true); return operation(s, 4, range(query, true), READ.nothing); }
  clear() { return operation(slot(this, StoreState), 5, null, READ.nothing); }
  createIndex(name, keyPath, options = {}) {
    const s = slot(this, StoreState); need(arguments, 2, "createIndex"); name = string(name); keyPath = strings(keyPath);
    const d = dictionary(options), multi = !!d.multiEntry, unique = !!d.unique;
    const id = command(8).u32(s.tx.id).u32(s.id).str(name).u32(pathNumber(keyPath)).u8(PATH_KIND(keyPath)).u8(unique).u8(multi).send().u32();
    kick(); return indexObject(s, id);
  }
  index(name) { const s = slot(this, StoreState); need(arguments, 1, "index"); return indexObject(s, command(13).u32(s.tx.id).u32(s.id).str(string(name)).send().u32()); }
  deleteIndex(name) { const s = slot(this, StoreState); need(arguments, 1, "deleteIndex"); command(9).u32(s.tx.id).u32(s.id).str(string(name)).send(); kick(); }
}
export class IDBIndex {
  constructor() { guard(arguments); }
  get name() { return slot(this, IndexState).meta().name; }
  set name(v) { const s = slot(this, IndexState); command(11).u32(s.tx.id).u32(s.store.id).u32(s.index).str(string(v)).send(); }
  get objectStore() { return slot(this, IndexState).store.object; }
  get keyPath() { return keyPathOf(slot(this, IndexState)); }
  get multiEntry() { return slot(this, IndexState).meta().multi; }
  get unique() { return slot(this, IndexState).meta().unique; }
}
// The methods that stores and indexes share.
for (const [Class, State] of [[IDBObjectStore, StoreState], [IDBIndex, IndexState]]) {
  const methods = {
    get(query) { const s = slot(this, State); need(arguments, 1, "get"); check(s); return operation(s, 0, range(query, true), READ.value); },
    getKey(query) { const s = slot(this, State); need(arguments, 1, "getKey"); check(s); return operation(s, 1, range(query, true), READ.key); },
    getAll(queryOrOptions = undefined, count = undefined) { const s = slot(this, State); return getAll(s, queryOrOptions, optionalCount(arguments), READ.values); },
    getAllKeys(queryOrOptions = undefined, count = undefined) { const s = slot(this, State); return getAll(s, queryOrOptions, optionalCount(arguments), READ.keys); },
    getAllRecords(options = {}) { const s = slot(this, State); return getAll(s, getAllOptions(options), undefined, READ.records, true); },
    count(query = undefined) { const s = slot(this, State); check(s); return operation(s, 2, range(query), READ.count); },
    openCursor(query = undefined, direction = "next") { return openCursor(slot(this, State), query, direction, false); },
    openKeyCursor(query = undefined, direction = "next") { return openCursor(slot(this, State), query, direction, true); },
  };
  for (const [name, value] of Object.entries(methods)) Object.defineProperty(Class.prototype, name, { value, writable: true, configurable: true });
}

export class IDBCursor {
  constructor() { guard(arguments); }
  get source() { return slot(this, CursorState).source.object; }
  get direction() { return slot(this, CursorState).direction; }
  get key() { return slot(this, CursorState).key; }
  get primaryKey() { return slot(this, CursorState).primaryKey; }
  get request() { return slot(this, CursorState).request.object; }
  advance(count) {
    const c = slot(this, CursorState); need(arguments, 1, "advance"); count = enforceRange(count, 2 ** 32 - 1);
    if (count === 0) throw new TypeError("The count can't be 0");
    again(c, command(21).u32(c.id).u32(count));
  }
  continue(target = undefined) {
    const c = slot(this, CursorState); checkCursor(c, 1);
    const k = target === undefined ? null : key(target), w = command(22).u32(c.id); again(c, w.opt(k, (k) => w.key(k)));
  }
  continuePrimaryKey(target, primaryKey) {
    const c = slot(this, CursorState); need(arguments, 2, "continuePrimaryKey"); checkCursor(c, 2);
    const k = key(target), p = key(primaryKey); again(c, command(23).u32(c.id).key(k).key(p));
  }
  update(value) {
    const c = slot(this, CursorState); need(arguments, 1, "update"); checkCursor(c, 3);
    const { store, tx } = c.source, copy = clone(tx, value), path = paths[store.meta().path];
    return storing(copy, null, (n) => {
      const w = command(24).u32(c.id).u32(n); if (path === null) w.u8(0); else writeKeyArg(w, copy, path);
      return placed(w.send().u32(), this, tx, READ.key).object;
    });
  }
  delete() { const c = slot(this, CursorState); return placed(command(25).u32(c.id).send().u32(), this, c.source.tx, READ.nothing).object; }
}
const checkCursor = (c, kind) => command(20).u32(c.id).u8(kind).send();
const again = (c, w) => { placed(w.send().u32(), null, null, c.request.read, c.request); };
export class IDBCursorWithValue extends IDBCursor {
  constructor() { guard(arguments); super(TOKEN); }
  get value() { return slot(this, CursorState).value; }
}

export class IDBRecord {
  constructor() { guard(arguments); }
  get key() { return slot(this, RecordState).key; }
  get primaryKey() { return slot(this, RecordState).primaryKey; }
  get value() { return slot(this, RecordState).value; }
}

const newRange = (lower, upper, lowerOpen, upperOpen) => wrap(IDBKeyRange, new RangeState({ lower, upper, lowerOpen: !!lowerOpen, upperOpen: !!upperOpen }));
export class IDBKeyRange {
  constructor() { guard(arguments); }
  get lower() { const { lower } = slot(this, RangeState); return lower ? E.decodeKey(lower) : undefined; }
  get upper() { const { upper } = slot(this, RangeState); return upper ? E.decodeKey(upper) : undefined; }
  get lowerOpen() { return slot(this, RangeState).lowerOpen; }
  get upperOpen() { return slot(this, RangeState).upperOpen; }
  includes(x) { const r = slot(this, RangeState); need(arguments, 1, "includes"); const k = key(x); return !!command(36).range(r).key(k).send().u8(); }
  static only(value) { need(arguments, 1, "only"); const k = key(value); return newRange(k, k, false, false); }
  static lowerBound(lower, open = false) { need(arguments, 1, "lowerBound"); return newRange(key(lower), null, open, true); }
  static upperBound(upper, open = false) { need(arguments, 1, "upperBound"); return newRange(null, key(upper), true, open); }
  static bound(lower, upper, lowerOpen = false, upperOpen = false) {
    need(arguments, 2, "bound"); const a = key(lower), b = key(upper); command(35).key(a).key(b).send(); return newRange(a, b, lowerOpen, upperOpen);
  }
}

for (const Class of [DOMStringList, IDBRequest, IDBOpenDBRequest, IDBVersionChangeEvent, IDBFactory, IDBDatabase, IDBTransaction, IDBObjectStore, IDBIndex, IDBCursor, IDBCursorWithValue, IDBRecord, IDBKeyRange]) expose(Class);
export const indexedDB = wrap(IDBFactory, new Factory());
export { Event, EventTarget };

/**
 * Which readings of the spec to follow, for experiments: each `false` goes back to the text's own algorithm. `eager` only
 * changes when the engine performs requests.
 * See `Opts` in lean/Idb/Tx.lean and lean/Idb/Connections.lean; `positionalCount` is in `getAll` above.
 */
export function setReadings({ cleanupOnlyActive = true, throwTerminates = true, failureDooms = true, serial = true, dropNew = true, committedOnly = true, abortFails = true, eager = false, positionalCount = true }) {
  literal = !positionalCount;
  command(38).u8([cleanupOnlyActive, throwTerminates, failureDooms, serial, dropNew, committedOnly, abortFails, eager].reduce((n, b, i) => n | (b << i), 0)).send();
}
