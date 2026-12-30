// What the page says while it waits (app.js shows it, worker.js sends the numbers), kept free of the DOM and of timers so
// node tests can run it. Every number comes from the worker's real counters: nothing here guesses a percentage.

export const SHOW_AFTER = 300;  // ms: an operation that answers sooner shows nothing (the page itself dims after 150); unchanged
export const FEED_LINES = 6;    // lines of the activity feed in the panel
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
  cidOf: "Looking up the record", explain: "Explaining the statement", analyze: "Running the statement again to measure it", bytecode: "Listing the statement's bytecode", schema: "Reading the table list",
};
const counters = (m) => (m?.requests ? `${plural(m.requests, "request", "requests")}, ${kb(m.bytes || 0)}` : "");

/** What to say for one operation: {text, fraction (null = indeterminate), announce (the part a screen reader hears, no counters)}. */
export function describe(op, m) {
  const stage = op === "boot" ? "boot" : op === "open" ? m?.stage || "header" : null;
  if (stage) {
    const restored = m?.restored ? `, ${plural(m.restored, "database page", "database pages")} restored from your last visit` : "";
    const say = {
      boot: "Reading the index description",
      header: "Reading the index header",
      store: "Restoring the database pages saved by your last visit",
      prefetch: "Fetching the shared database pages",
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
    return { text: `Fetching database pages${c ? `: ${c}` : ""}`, fraction: f, announce: "Fetching database pages" };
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
  begin(id, op, now) { this.ops.set(id, { id, op, t0: now, last: now, msg: null, feed: new Feed() }); }
  /** Feed lines the page itself has (the boot stage is its own, the worker knows nothing of it). */
  note(id, events) { this.ops.get(id)?.feed.add(events); }
  end(id) { this.ops.delete(id); }
  /** A progress message: only ever updates a pending operation; a reply is handled by end(), never by this. */
  update(m, now) {
    const o = this.ops.get(m?.opId);
    if (!o || !isProgress(m)) return false;
    o.msg = m;
    o.last = now;
    if (m.feed?.length) o.feed.add(m.feed);
    return true;
  }
  get active() { return this.ops.size > 0; }
  /** null while nothing is pending or the oldest operation is younger than showAfter (nothing flashes). */
  view(now) {
    const o = [...this.ops.values()].sort((a, b) => a.id - b.id)[0];
    if (!o || now - o.t0 < this.showAfter) return null;
    const d = { ...describe(o.op, o.msg), lines: o.feed.lines, v: o.feed.v, id: o.id };
    if (now - o.last < this.stallAfter) return d;
    const waiting = o.op === "boot" || !o.msg || o.msg.fetching;
    const text = waiting ? "Still waiting for the server\u2026" : "Still working\u2026";
    const c = o.msg ? counters(o.msg) : "";
    return { text: c ? `${text} (${c} so far)` : text, fraction: null, announce: text, stalled: true, lines: d.lines, v: d.v, id: d.id };
  }
}

// ---------------------------------------------------------------------- the activity feed (what the worker is doing)
/** One line of SQL for the feed: whitespace collapsed, long IN lists as "(… 50 ids)", the length capped. The first keyword is
 * never lost (nothing is cut from the front). Memoised: a page issues the same statements again and again. */
const SQL_CAP = 110, memo = new Map();
export function shortSql(sql, cap = SQL_CAP) {
  const key = `${cap}\u0000${sql}`;
  let out = memo.get(key);
  if (out !== undefined) return out;
  out = String(sql).replace(/\s+/g, " ").trim()
    .replace(/\bIN\s*\(([^()]*)\)/gi, (all, list) => { const n = list.split(",").length; return n > 4 ? `IN (\u2026 ${n} ids)` : all; });
  if (out.length > cap) out = `${out.slice(0, cap - 1).trimEnd()}\u2026`;
  if (memo.size > 300) memo.clear();
  memo.set(key, out);
  return out;
}

const nf = (n) => Number(n).toLocaleString("en");
export const fmtMs = (ms) => (ms < 1 ? "<1 ms" : ms < 10 ? `${ms.toFixed(1)} ms` : ms < 10000 ? `${Math.round(ms)} ms` : `${(ms / 1000).toFixed(1)} s`);
const SAY = {
  boot: "Reading the index description", header: "Reading the index header", store: "Restoring the saved database pages",
  prefetch: "Fetching the shared database pages", engine: "Starting the database engine", open: "Opening the index",
};

/** The words of one feed line. Kinds: sql, net (database pages p1..p2), stage, restored, saved, mem. */
export function lineText(l) {
  switch (l.k) {
    case "sql": return l.s;
    case "net": return `Fetching ${l.p1 === l.p2 ? `database page ${nf(l.p1)}` : `database pages ${nf(l.p1)}-${nf(l.p2)}`}, ${kb(l.bytes)}`;
    case "stage": return SAY[l.name] || String(l.name);
    case "restored": return `${plural(l.count, "database page", "database pages")} restored from your saved copy`;
    case "saved": return `${plural(l.count, "database page", "database pages")} from your saved copy`;
    case "mem": return `${plural(l.count, "database page read", "database page reads")} from memory`;
    default: return "";
  }
}

/** The last few lines of what an operation did, newest last. Fixed size; `v` changes whenever the lines do. */
export class Feed {
  constructor(cap = FEED_LINES) { this.cap = cap; this.lines = []; this.v = 0; }
  add(events) {
    for (const e of events || []) {
      if (!e) continue;
      if (e.k === "done") { const l = this.lines.find((x) => x.n === e.n); if (l) l.ms = e.ms; continue; }
      if (e.k === "cache") {
        for (const k of ["saved", "mem"]) if (e[k] > 0) this.merge(k, e[k]);
        continue;
      }
      if (!lineText(e)) continue;
      this.lines.push({ ...e });
    }
    if (this.lines.length > this.cap) this.lines.splice(0, this.lines.length - this.cap);
    this.v++;
  }
  /** Cache lines of one kind that follow each other become one line with the sum, so a warm load reads "62 database pages ...". */
  merge(k, count) {
    const last = this.lines.at(-1);
    if (last?.k === k) last.count += count;
    else this.lines.push({ k, count });
  }
}

// ---------------------------------------------------------------------- closing the panel
/** The panel can be closed with its button or Escape; it stays closed until the next full page load (this object lives in the
 * page, nothing is stored) and the stats section offers "Show activity". Closing never touches the screen-reader status. */
export class PanelState {
  constructor() { this.closed = false; }
  close() { this.closed = true; }
  reopen() { this.closed = false; }
  visible(view) { return Boolean(view) && !this.closed; }
  /** A key pressed while focus is inside the panel: true when it closed it. */
  key(k) { if (k === "Escape" && !this.closed) { this.close(); return true; } return false; }
}
