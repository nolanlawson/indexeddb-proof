// DOM events. Node's EventTarget has no event path and hides the listeners' exceptions, and IndexedDB needs both:
// events travel from a request to its transaction and connection, and a throwing listener aborts the transaction.
import { createRequire } from "node:module";
import { checkpoint } from "./engine.mjs";
const { markAsUncloneable = () => {} } = createRequire(import.meta.url)("node:worker_threads");

// Internal state of any object, hidden from script: `slot(object)`.
class Slot extends function (o) { return o; } {
  #value; constructor(o) { super(o); }
  static get(o) { return typeof o === "object" && o !== null && #value in o ? o.#value : undefined; }
  static set(o, v) { if (!(#value in o)) new Slot(o); o.#value = v; }
}
export const setSlot = (object, value) => { Slot.set(object, value); markAsUncloneable(object); return value; };
export const slot = (object, Kind) => { const s = Slot.get(object); if (!(s instanceof Kind)) throw new TypeError("Illegal invocation"); return s; };
export const slotIf = (object, Kind) => { const s = Slot.get(object); return s instanceof Kind ? s : undefined; };

/** Makes a class look like a Web IDL interface: enumerable members and a class string. */
export function expose(Class, constants = {}) {
  for (const [on, skip] of [[Class.prototype, ["constructor"]], [Class, ["length", "name", "prototype"]]]) {
    for (const k of Object.getOwnPropertyNames(on)) if (!skip.includes(k)) Object.defineProperty(on, k, { enumerable: true });
    for (const [k, value] of Object.entries(constants)) Object.defineProperty(on, k, { value, enumerable: true });
  }
  Object.defineProperty(Class.prototype, Symbol.toStringTag, { value: Class.name, configurable: true });
  return Class;
}
export function need(args, n, what) { if (args.length < n) throw new TypeError(`${what} requires ${n} argument${n > 1 ? "s" : ""}`); }

class EventState { type; bubbles; cancelable; composed; path = []; currentTarget = null; target = null; phase = 0; stopped = false; stoppedNow = false; canceled = false; passive = false; dispatching = false; trusted = false; time = performance.now(); }
export class Event {
  constructor(type, init = {}) {
    need(arguments, 1, "Event"); const s = setSlot(this, new EventState());
    if (init !== null && typeof init !== "object" && typeof init !== "function") throw new TypeError("Event: not a dictionary");
    s.type = `${type}`; s.bubbles = !!init?.bubbles; s.cancelable = !!init?.cancelable; s.composed = !!init?.composed;
    Object.defineProperty(this, "isTrusted", { get: isTrusted, enumerable: true });
  }
  get type() { return slot(this, EventState).type; }
  get target() { return slot(this, EventState).target; }
  get srcElement() { return slot(this, EventState).target; }
  get currentTarget() { return slot(this, EventState).currentTarget; }
  get eventPhase() { return slot(this, EventState).phase; }
  get bubbles() { return slot(this, EventState).bubbles; }
  get cancelable() { return slot(this, EventState).cancelable; }
  get composed() { return slot(this, EventState).composed; }
  get timeStamp() { return slot(this, EventState).time; }
  get defaultPrevented() { return slot(this, EventState).canceled; }
  get cancelBubble() { return slot(this, EventState).stopped; }
  set cancelBubble(v) { if (v) slot(this, EventState).stopped = true; }
  get returnValue() { return !slot(this, EventState).canceled; }
  set returnValue(v) { if (!v) cancel(slot(this, EventState)); }
  composedPath() { return slot(this, EventState).path.slice(); }
  stopPropagation() { slot(this, EventState).stopped = true; }
  stopImmediatePropagation() { const s = slot(this, EventState); s.stopped = s.stoppedNow = true; }
  preventDefault() { cancel(slot(this, EventState)); }
  initEvent(type, bubbles = false, cancelable = false) {
    need(arguments, 1, "initEvent"); const s = slot(this, EventState); if (s.dispatching) return;
    Object.assign(s, { type: `${type}`, bubbles: !!bubbles, cancelable: !!cancelable, stopped: false, stoppedNow: false, canceled: false, trusted: false, target: null });
  }
}
const { get: isTrusted } = Object.getOwnPropertyDescriptor({ get isTrusted() { return slot(this, EventState).trusted; } }, "isTrusted");
const cancel = (s) => { if (s.cancelable && !s.passive) s.canceled = true; };
expose(Event, { NONE: 0, CAPTURING_PHASE: 1, AT_TARGET: 2, BUBBLING_PHASE: 3 });

/** Base of every target's internal state. `parent` is "get the parent". */
export class Target { object; listeners = []; handlers = {}; constructor(object) { this.object = object; } get parent() { return null; } }
export class EventTarget {
  constructor() { setSlot(this, new Target(this)); }
  addEventListener(type, callback, options = undefined) {
    need(arguments, 2, "addEventListener"); const t = slot(this, Target), o = listenerOptions(options); type = `${type}`;
    if (callback === null || callback === undefined) return;
    if (typeof callback !== "function" && typeof callback !== "object") throw new TypeError("addEventListener: not a listener");
    if (o.signal?.aborted || t.listeners.some((l) => l.type === type && l.callback === callback && l.capture === o.capture)) return;
    t.listeners.push({ type, callback, ...o, removed: false });
    o.signal?.addEventListener("abort", () => this.removeEventListener(type, callback, o), { once: true });
  }
  removeEventListener(type, callback, options = undefined) {
    need(arguments, 2, "removeEventListener"); const t = slot(this, Target), { capture } = listenerOptions(options);
    remove(t, t.listeners.find((l) => l.type === `${type}` && l.callback === callback && l.capture === capture));
  }
  dispatchEvent(event) {
    need(arguments, 1, "dispatchEvent"); const s = slot(event, EventState);
    if (s.dispatching) throw new DOMException("Already being dispatched", "InvalidStateError");
    s.trusted = false; dispatch(slot(this, Target), event); return !s.canceled;
  }
}
expose(EventTarget);
const remove = (t, l) => { if (l) { l.removed = true; t.listeners.splice(t.listeners.indexOf(l), 1); } };
const listenerOptions = (o) => (typeof o === "object" && o !== null ? { capture: !!o.capture, once: !!o.once, passive: !!o.passive, signal: o.signal } : { capture: !!o, once: false, passive: false, signal: undefined });

/** Adds `on...` attributes. */
export function handlers(Class, names) {
  for (const name of names) Object.defineProperty(Class.prototype, `on${name}`, {
    enumerable: true, configurable: true,
    ...Object.getOwnPropertyDescriptor({ get [`on${name}`]() { return slot(this, Target).handlers[name]?.value ?? null; } }, `on${name}`),
    set: Object.getOwnPropertyDescriptor({ set [`on${name}`](v) {
      const t = slot(this, Target), h = t.handlers[name]; v = typeof v === "function" || (typeof v === "object" && v !== null) ? v : null;
      if (h && v) { h.value = v; return; }
      if (h) { remove(t, h.listener); delete t.handlers[name]; return; }
      if (!v) return;
      const handler = (t.handlers[name] = { value: v });
      handler.listener = { type: name, capture: false, once: false, passive: false, removed: false,
        callback(event) { if (typeof handler.value === "function" && handler.value.call(this, event) === false) event.preventDefault(); } };
      t.listeners.push(handler.listener);
    } }, `on${name}`).set });
}

const report = (e) => (typeof globalThis.reportError === "function" ? globalThis.reportError(e) : process.nextTick(() => { throw e; }));

/**
 * "Dispatch". Returns "legacyOutputDidListenersThrowFlag" and whether the event was canceled. The engine passes
 * `afterCallback` when no script is on the stack: then each listener is followed by a microtask checkpoint.
 */
export function dispatch(target, event, afterCallback) {
  const s = slot(event, EventState), path = []; let threw = false;
  for (let t = target; t; t = t.parent) path.push(t);
  Object.assign(s, { dispatching: true, target: target.object, path: path.map((t) => t.object) });
  if (afterCallback) s.trusted = true;
  const invoke = (t, phase, capture) => {
    if (s.stopped) return; s.phase = phase; s.currentTarget = t.object;
    for (const l of t.listeners.slice()) {
      if (l.removed || l.type !== s.type || l.capture !== capture) continue;
      if (l.once) remove(t, l);
      s.passive = l.passive;
      try {
        if (typeof l.callback === "function") l.callback.call(t.object, event);
        else { const f = l.callback.handleEvent; if (typeof f !== "function") throw new TypeError("handleEvent is not a function"); f.call(l.callback, event); }
      } catch (e) { threw = true; report(e); }
      s.passive = false;
      if (afterCallback) { checkpoint(); afterCallback(); }
      if (s.stoppedNow) return;
    }
  };
  for (let i = path.length - 1; i >= 0; i--) invoke(path[i], i ? 1 : 2, true);
  for (let i = 0; i < path.length; i++) if (!i || s.bubbles) invoke(path[i], i ? 3 : 2, false);
  Object.assign(s, { phase: 0, currentTarget: null, path: [], dispatching: false, stopped: false, stoppedNow: false });
  return { threw, canceled: s.canceled };
}
