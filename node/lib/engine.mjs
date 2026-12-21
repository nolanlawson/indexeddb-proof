// The line to the compiled Lean engine: commands and answers as bytes (see "Bytes" and "Commands" in lean/Engine.lean),
// and the conversions between JS values and keys, which the spec defines on JS values.
import { createRequire } from "node:module";
import { types } from "node:util";
const native = createRequire(import.meta.url)("../build/idb.node");
export const checkpoint = native.checkpoint;

export const error = (name, message = name) => (name === "TypeError" ? new TypeError(message) : new DOMException(message, name));

class Writer {
  constructor(size) { this.bytes = new Uint8Array(size); this.view = new DataView(this.bytes.buffer); this.at = 0; }
  room(n) {
    if (this.at + n <= this.bytes.length) return;
    const old = this.bytes; this.bytes = new Uint8Array(Math.max(old.length * 2, this.at + n)); this.bytes.set(old);
    this.view = new DataView(this.bytes.buffer);
  }
  u8(x) { this.room(1); this.bytes[this.at++] = x; return this; }
  u32(x) { this.room(4); this.view.setUint32(this.at, x); this.at += 4; return this; }
  u64(x) { return this.u32(Math.floor(x / 2 ** 32)).u32(x % 2 ** 32); }
  f64(x) { this.room(8); this.view.setFloat64(this.at, x === 0 ? 0 : x); this.at += 8; return this; }
  str(s) { this.u32(s.length); this.room(2 * s.length); for (let i = 0; i < s.length; i++, this.at += 2) this.view.setUint16(this.at, s.charCodeAt(i)); return this; }
  raw(b) { this.room(b.length); this.bytes.set(b, this.at); this.at += b.length; return this; }
  opt(x, f) { return x === undefined || x === null ? this.u8(0) : (this.u8(1), f(x), this); }
  key(k) { return this.raw(k); }                       // keys are kept as their bytes
  range(r) { const k = (x) => this.raw(x); return r ? this.opt(r.lower, k).opt(r.upper, k).u8(r.lowerOpen).u8(r.upperOpen) : this.u32(0); }
  send() { return new Reader(native.call(this.bytes.subarray(0, this.at))); }
}

class Reader {
  constructor(buffer) { this.view = new DataView(buffer); this.at = 0; if (this.u8()) throw error(this.ascii()); }
  u8() { return this.view.getUint8(this.at++); }
  u32() { this.at += 4; return this.view.getUint32(this.at - 4); }
  u64() { return this.u32() * 2 ** 32 + this.u32(); }
  f64() { this.at += 8; return this.view.getFloat64(this.at - 8); }
  list(f) { return Array.from({ length: this.u32() }, f); }
  ascii() { return String.fromCharCode(...this.list(() => this.u8())); }
  str() { let s = ""; for (let n = this.u32(); n--; this.at += 2) s += String.fromCharCode(this.view.getUint16(this.at)); return s; }
  opt(f) { return this.u8() ? f() : null; }
  key() { // "Convert a key to a value"
    switch (this.u8()) {
      case 0: return this.f64();
      case 1: return new Date(this.f64());
      case 2: return this.str();
      case 3: { const n = this.u32(); this.at += n; return this.view.buffer.slice(this.at - n, this.at); }
      default: { const a = []; for (let i = 0, n = this.u32(); i < n; i++) Object.defineProperty(a, i, { value: this.key(), writable: true, enumerable: true, configurable: true }); return a; }
    }
  }
}

// One buffer for all commands. Nothing that can run script happens between `command` and `send`.
const shared = new Writer(4096);
export const command = (op) => { shared.at = 0; return shared.u8(op); };
export const decodeKey = (bytes) => { const r = Object.create(Reader.prototype); r.view = new DataView(bytes.slice().buffer); r.at = 0; return r.key(); };

// "Convert a value to a key": the key's bytes, or one of these two.
export const INVALID_VALUE = Symbol("invalid value"), INVALID_TYPE = Symbol("invalid type");
export function toKey(input, seen) { const w = new Writer(16), bad = encode(w, input, seen ?? new Set()); return bad ?? w.bytes.slice(0, w.at); }
export const isKey = (k) => typeof k !== "symbol";

function encode(w, input, seen) {
  if (seen.has(input)) return INVALID_VALUE;
  if (typeof input === "number") { if (Number.isNaN(input)) return INVALID_VALUE; w.u8(0).f64(input); return; }
  if (typeof input === "string") { w.u8(2).str(input); return; }
  if (typeof input !== "object" || input === null) return INVALID_TYPE;
  if (types.isDate(input)) { const ms = Date.prototype.getTime.call(input); if (Number.isNaN(ms)) return INVALID_VALUE; w.u8(1).f64(ms); return; }
  if (ArrayBuffer.isView(input) || types.isAnyArrayBuffer(input)) {
    const view = ArrayBuffer.isView(input), buffer = view ? input.buffer : input;
    if (types.isSharedArrayBuffer(buffer)) return INVALID_TYPE;
    if (buffer.detached) return INVALID_VALUE;
    const bytes = view ? new Uint8Array(buffer, input.byteOffset, input.byteLength) : new Uint8Array(buffer);
    w.u8(3).u32(bytes.length).raw(bytes); return;
  }
  if (Array.isArray(input) && !types.isProxy(input)) { // an "Array exotic object"
    const length = toLength(input.length); seen.add(input); w.u8(4).u32(length);
    for (let i = 0; i < length; i++) {
      if (!Object.hasOwn(input, i)) return INVALID_VALUE;
      if (encode(w, input[i], seen)) return INVALID_VALUE;
    }
    return;
  }
  return INVALID_TYPE;
}
const toLength = (x) => Math.min(Math.max(Math.trunc(Number(x)) || 0, 0), Number.MAX_SAFE_INTEGER);

// Appends what a key path found, for an index. `multi` follows "convert a value to a multiEntry key"; Lean drops duplicates.
export function writeIndexKey(w, value, multi) {
  if (value === FAILURE) return w.u8(0);
  if (multi && Array.isArray(value)) {
    const keys = [], seen = new Set([value]);
    for (let i = 0; i < value.length; i++) { const k = toKey(value[i], seen); if (isKey(k)) keys.push(k); }
    w.u8(2).u32(keys.length); for (const k of keys) w.key(k); return w;
  }
  const k = toKey(value); return isKey(k) ? w.u8(1).key(k) : w.u8(0);
}

// ---- Key paths. They are only evaluated on the engine's own clones, so no script can run.
const IDENTIFIER = /^[$_\p{ID_Start}][$\u200c\u200d\p{ID_Continue}]*$/u;
const validString = (p) => p === "" || p.split(".").every((x) => IDENTIFIER.test(x));
export const isValidKeyPath = (p) => (typeof p === "string" ? validString(p) : p.length > 0 && p.every(validString));

export const FAILURE = Symbol("failure");
export function evaluateKeyPath(value, path) {
  if (Array.isArray(path)) { const r = path.map((p) => evaluateKeyPath(value, p)); return r.includes(FAILURE) ? FAILURE : r; }
  if (path === "") return value;
  for (const name of path.split(".")) {
    if (typeof value === "string" && name === "length") value = value.length;
    else if (Array.isArray(value) && name === "length") value = value.length;
    else if (value instanceof Blob && (name === "size" || name === "type")) value = value[name];
    else if (typeof File === "function" && value instanceof File && (name === "name" || name === "lastModified")) value = value[name];
    else {
      if (typeof value !== "object" || value === null || !Object.hasOwn(value, name)) return FAILURE;
      value = value[name]; if (value === undefined) return FAILURE;
    }
  }
  return value;
}
const isObject = (x) => typeof x === "object" && x !== null;
export function canInject(value, path) {
  for (const name of path.split(".").slice(0, -1)) {
    if (!isObject(value)) return false;
    if (!Object.hasOwn(value, name)) return true;
    value = value[name];
  }
  return isObject(value);
}
export function inject(value, path, key) {
  const names = path.split("."), last = names.pop();
  const set = (o, k, v) => Object.defineProperty(o, k, { value: v, writable: true, enumerable: true, configurable: true });
  for (const name of names) { if (!Object.hasOwn(value, name)) set(value, name, {}); value = value[name]; }
  set(value, last, key);
}
