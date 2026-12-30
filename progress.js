// What the page says while it waits (app.js shows it, worker.js sends the numbers), kept free of the DOM and of timers so
// node tests can run it. Every number comes from the worker's real counters: nothing here guesses a percentage.

export const SHOW_AFTER = 300;  // ms: an operation that answers sooner shows nothing (the page itself dims after 150)
export const STALL_AFTER = 6000; // ms without a progress message: say so
export const MIN_GAP = 125;     // ms between two progress messages from the worker (at most 8 a second)

/** The start-up stages in the order open() goes through them (boot is the page's own: fetching bootstrap.json). */
export const STAGES = ["boot", "header", "store", "prefetch", "engine", "open"];

/** A progress message is told apart from a reply by its flag; it never carries `id`, which is what call() matches replies on. */
export const isProgress = (m) => Boolean(m) && m.progress === 1 && !("id" in m);

/** Worker side: `gate(now, force)` is true at most once per `minGap` ms unless forced (stage changes are always sent). */
export function makeGate(minGap = MIN_GAP) {
  let last = -Infinity;
  return (now, force = false) => {
    if (!force && now - last < minGap) return false;
    last = now;
    return true;
  };
}

export const kb = (n) => (n < 1e6 ? `${Math.round(n / 1e3)} kB` : `${(n / 1e6).toFixed(1)} MB`);
const plural = (n, one, many) => `${n} ${n === 1 ? one : many}`;

/** done/total as 0..1, or null when the total is not genuinely known (then the bar stays indeterminate). */
export function fraction(done, total) {
  if (!(total > 0) || !(done >= 0)) return null;
  return Math.min(1, done / total);
}

const WHAT = {
  search: "Searching the index", counts: "Counting the matches", record: "Opening the record", almanac: "Loading the Almanac",
  sql: "Running your SQL", bodies: "Loading the text of the results", edges: "Loading more links", cids: "Looking up the links",
  cidOf: "Looking up the record", schema: "Reading the table list",
};
const counters = (m) => (m?.requests ? `${plural(m.requests, "request", "requests")}, ${kb(m.bytes || 0)}` : "");

/** What to say for one operation: {text, fraction (null = indeterminate), announce (the part a screen reader hears, no counters)}. */
export function describe(op, m) {
  const stage = op === "boot" ? "boot" : op === "open" ? m?.stage || "header" : null;
  if (stage) {
    const restored = m?.restored ? `, ${plural(m.restored, "page", "pages")} restored from your last visit` : "";
    const say = {
      boot: "Reading the index description",
      header: "Reading the index header",
      store: "Restoring pages saved by your last visit",
      prefetch: "Fetching the shared index pages",
      engine: "Starting the database engine",
      open: "Opening the index",
    }[stage];
    if (stage === "prefetch") {
      const f = fraction(m.done, m.total);
      const of = f === null ? "" : `: ${kb(m.done)} of ${kb(m.total)}`;
      return { text: `${say}${of}${restored}`, fraction: f, announce: say };
    }
    return { text: `${say}${stage === "header" || stage === "boot" || stage === "store" ? "" : restored}`, fraction: null, announce: say };
  }
  const what = WHAT[op] || "Working";
  const c = counters(m);
  if (m?.fetching) {
    const f = fraction(m.done, m.total);
    return { text: `Fetching pages of the index${c ? `: ${c}` : ""}`, fraction: f, announce: "Fetching pages of the index" };
  }
  return { text: c ? `${what}: ${c} so far` : `${what}`, fraction: null, announce: what };
}

/** The operations the page is waiting for, and what to show about the oldest of them at a given moment. */
export class Tracker {
  constructor({ showAfter = SHOW_AFTER, stallAfter = STALL_AFTER } = {}) {
    this.showAfter = showAfter;
    this.stallAfter = stallAfter;
    this.ops = new Map();
  }
  begin(id, op, now) { this.ops.set(id, { id, op, t0: now, last: now, msg: null }); }
  end(id) { this.ops.delete(id); }
  /** A progress message: only ever updates a pending operation; a reply is handled by end(), never by this. */
  update(m, now) {
    const o = this.ops.get(m?.opId);
    if (!o || !isProgress(m)) return false;
    o.msg = m;
    o.last = now;
    return true;
  }
  get active() { return this.ops.size > 0; }
  /** null while nothing is pending or the oldest operation is younger than showAfter (nothing flashes). */
  view(now) {
    const o = [...this.ops.values()].sort((a, b) => a.id - b.id)[0];
    if (!o || now - o.t0 < this.showAfter) return null;
    const d = describe(o.op, o.msg);
    if (now - o.last < this.stallAfter) return d;
    const waiting = o.op === "boot" || !o.msg || o.msg.fetching;
    const text = waiting ? "Still waiting for the server\u2026" : "Still working\u2026";
    const c = o.msg ? counters(o.msg) : "";
    return { text: c ? `${text} (${c} so far)` : text, fraction: null, announce: text, stalled: true };
  }
}
