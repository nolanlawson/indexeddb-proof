// Shared by the model (Node) and the browser pages: builds keys and values from descriptions, and describes what came back.
globalThis.S = (() => {
  const noise = (n, seed) => { const a = new Uint8Array(n); let x = (seed * 2654435761 + 12345) >>> 0 || 1; for (let i = 0; i < n; i++) { x ^= x << 13; x >>>= 0; x ^= x >>> 17; x ^= x << 5; x >>>= 0; a[i] = x; } return a; };
  const key = (k) => typeof k === "number" ? k : Array.isArray(k) ? k.map(key) : "s" in k ? k.s.repeat(k.n ?? 1) : "b" in k ? new Uint8Array(k.b).buffer : new Date(k.d);
  const text = (n, seed, how) => { if (how === "flat") return String.fromCharCode(97 + (seed % 26)).repeat(n); const a = noise(n, seed); let s = ""; for (let i = 0; i < n; i += 8192) s += String.fromCharCode(...(how === "wide" ? Array.from(a.subarray(i, i + 8192), (c) => 0x3b0 + c) : Array.from(a.subarray(i, i + 8192), (c) => 32 + (c % 95)))); return s; };
  function big([t, n, seed, x]) {
    if (t === "none") return seed; if (t === "text") return text(n, seed, x); if (t === "buf") return noise(n, seed).buffer; if (t === "view") return noise(n + 24, seed).subarray(8, 8 + n);
    if (t === "blob") return new Blob([noise(n, seed)], { type: x }); if (t === "file") return new File([noise(n, seed)], x, { type: "text/x-" + (seed % 5), lastModified: 1e12 + seed });
    if (t === "blobs") { const b = new Blob([noise(n, seed)]), c = new Blob([noise(n >> 1, seed + 1)], { type: "a/b" }); return [b, { in: new Map([["c", c]]) }, b, text(n, seed, "flat")]; }
    if (t === "slice") return new Blob([noise(n, seed)]).slice(n >> 2, n >> 1, "x/y");
    const cyc = { z: 1 }; cyc.me = cyc;
    return [new Map([[1, new Set(["a", -0])]]), [NaN, -0, undefined, null, 10n ** 30n], Object.assign(Array(5), { 3: "x" }), "\ud800\udc00\ud800", cyc, /a+/gi, new Date(NaN), new Float64Array([1.5, NaN]), [new Number(3), new String("q"), true], new RangeError("m")][seed % 10];
  }
  const hash = async (bytes) => [...new Uint8Array(await crypto.subtle.digest("SHA-1", bytes))].slice(0, 5).map((b) => b.toString(16).padStart(2, "0")).join("");
  const fnv = (s) => { let h = 2166136261; for (let i = 0; i < s.length; i++) h = Math.imul(h ^ s.charCodeAt(i), 16777619); return (h >>> 0).toString(16); };
  const showKey = (k) => typeof k === "number" ? String(k) : k instanceof Date ? "D" + +k : typeof k === "string" ? (k.length > 30 ? `'${k.length}#${fnv(k)}` : JSON.stringify(k)) : Array.isArray(k) ? `[${k.map(showKey)}]` : k === undefined ? "undefined" : "B" + [...new Uint8Array(k)].join(".");
  async function show(v, seen = []) {
    if (typeof v === "string") { if (v.length <= 40) return JSON.stringify(v); return `text(${v.length} ${fnv(v)})`; }
    if (typeof v !== "object" || v === null) return Object.is(v, -0) ? "-0" : typeof v === "bigint" ? v + "n" : String(v);
    if (seen.includes(v)) return "cycle" + seen.indexOf(v); seen = [...seen, v]; const kind = Object.prototype.toString.call(v).slice(8, -1);
    if (v instanceof Blob) { const head = `${kind}(${v.size} ${v.type}${kind === "File" ? ` ${v.name} ${v.lastModified}` : ""}`; try { const b = await v.arrayBuffer(); return `${head} ${b.byteLength === v.size ? "" : "GOT " + b.byteLength + " "}${await hash(b)})`; } catch (e) { return `${head} UNREADABLE ${e.name})`; } }
    if (v instanceof ArrayBuffer) return `buf(${v.byteLength} ${await hash(v)})`; if (ArrayBuffer.isView(v)) return `${kind}(${v.byteOffset}+${v.byteLength}/${v.buffer.byteLength} ${await hash(new Uint8Array(v.buffer, v.byteOffset, v.byteLength).slice())})`;
    if (v instanceof Map) { const o = []; for (const [a, b] of v) o.push(`${await show(a, seen)}=>${await show(b, seen)}`); return `Map{${o}}`; } if (v instanceof Set) { const o = []; for (const a of v) o.push(await show(a, seen)); return `Set{${o}}`; }
    if (v instanceof Date) return "Date" + +v; if (v instanceof RegExp) return String(v); if (v instanceof Error) return `${v.name}:${v.message}`; if (v instanceof Number || v instanceof String) return `${kind}(${v})`;
    const o = []; for (const k of Object.keys(v)) o.push(`${k}:${await show(v[k], seen)}`); return Array.isArray(v) ? `[${v.length}|${o}]` : `{${o}}`;
  }
  const value = ({ id, a, b, big: x }) => { const o = {}; if (id !== undefined) o.id = key(id); if (a !== undefined) o.a = a === "bad" ? { no: 1 } : key(a); if (b !== undefined) o.b = b.map((x) => (x === "bad" ? null : key(x))); o.big = big(x); return o; };
  return { key, big, value, showKey, show, fnv };
})();
