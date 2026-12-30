// "Stats for nerds": the log of what this visit did (stages, operations, SQL, network, cache), kept in memory and, bounded,
// in localStorage for later debugging. DOM-free so node tests can run it. The stored log is read back only to be shown on
// this view (never fed into a search or anything else); it holds the visitor's own queries and stays in their browser.
import { fmtMs, kb } from "./progress.js";

export const KEY = "farmhand-stats";
export const VERSION = 1;
export const MAX_OPS = 200;        // operations kept across visits; the oldest go first
export const MAX_BYTES = 200_000;  // of stored JSON; the oldest operations go first until it fits
export const MAX_SQL = 25;         // statements and fetches kept per operation (the count is kept beside)
export const MAX_LABEL = 80;

/** Every worker op in plain words (statslog test: this covers every op in worker.js OPS). */
export const OP_WORDS = {
  open: "opening the index", explain: "explaining a statement", schema: "reading the table list", search: "searching", counts: "counting the matches",
  bodies: "loading the text of the results", record: "opening a record", edges: "loading more links", almanac: "loading the Almanac",
  cidOf: "looking up a record address", cids: "looking up link addresses", sql: "running your SQL", searchSql: "building the search SQL",
};
export const opWords = (op) => OP_WORDS[op] || op;

const plural = (n, one, many) => `${n} ${n === 1 ? one : many}`;

/** The summary line under the page: "Last: searching, 2 requests, 16 kB, 389 ms. Session: 721 kB." */
export function summary(op, stats, sessionBytes) {
  return `Last: ${opWords(op)}, ${plural(stats.requests, "request", "requests")}, ${kb(stats.bytes)}, ${Math.round(stats.ms)} ms. Session: ${kb(sessionBytes)}.`;
}

/** One finished operation as the log keeps it, from the page's call and the worker's reply stats. */
export function entry(op, label, stats, now = Date.now()) {
  const d = stats.detail || {};
  const raw = (d.sql || []).slice(0, MAX_SQL);
  const sql = raw.map(([s, ms]) => [String(s).slice(0, 200), Math.round(ms * 100) / 100]);
  const net = (d.net || []).slice(0, MAX_SQL).map(([p1, p2, ms]) => [p1, p2, Math.round(ms)]);
  return {
    t: now, op, label: String(label || "").slice(0, MAX_LABEL), ms: Math.round(stats.ms), req: stats.requests, bytes: stats.bytes,
    saved: d.saved || 0, mem: d.mem || 0, sql, x: raw.map(([, , full, bind]) => [full ?? null, bind ?? null]), sqlN: d.sqlN || sql.length, net, netN: d.netN || net.length,
  };
}

/** The opening steps of this visit as rows {name, ms, note}: the worker's laps are cumulative, so they are differenced. */
export function stageRows(bootMs, timing, prefetchBytes = 0) {
  const t = timing || {};
  const lap = (from, to) => (typeof t[to] === "number" ? Math.max(0, t[to] - (from ? t[from] || 0 : 0)) : null);
  const rows = [
    { name: "Index description (bootstrap)", ms: bootMs ?? null },
    { name: "Index header", ms: lap(null, "header") },
    { name: "Restore from your saved copy", ms: lap("header", "store"), note: t.persistent ? `${plural(t.storedBlocks || 0, "database page", "database pages")}` : "no saved copy in this browser" },
    { name: "Fetch the shared database pages", ms: lap("store", "prefetch"), note: prefetchBytes ? kb(prefetchBytes) : "nothing to fetch" },
    { name: "Start the engine", ms: lap("prefetch", "wasm") },
    { name: "Open the database", ms: lap("wasm", "db") },
  ];
  return rows;
}

const isObj = (x) => x !== null && typeof x === "object" && !Array.isArray(x);

/** The stored log. `storage` is localStorage or anything with getItem/setItem/removeItem; every access is guarded. */
export class StatsLog {
  constructor(storage = globalThis.localStorage, now = Date.now, { maxOps = MAX_OPS, maxBytes = MAX_BYTES } = {}) {
    Object.assign(this, { now, maxOps, maxBytes });
    this.storage = null;
    try { this.storage = storage || null; } catch { /* a browser that refuses even the property */ }
    this.past = this.read();
    this.visit = { t: now(), build: "", stages: [], cache: null, ops: [] };
  }

  /** The earlier visits from storage; [] for nothing, a corrupt value, another version or a refusal. */
  read() {
    try {
      const raw = this.storage?.getItem(KEY);
      if (!raw) return [];
      const j = JSON.parse(raw);
      if (!isObj(j) || j.v !== VERSION || !Array.isArray(j.visits)) return [];
      return j.visits.filter((v) => isObj(v) && Array.isArray(v.ops) && typeof v.t === "number")
        .map((v) => ({ t: v.t, build: String(v.build || ""), stages: Array.isArray(v.stages) ? v.stages : [], cache: isObj(v.cache) ? v.cache : null,
          ops: v.ops.filter(isObj) }));
    } catch { return []; }
  }

  add(e) { this.visit.ops.push(e); this.trim(); }
  get ops() { return this.visit.ops; }
  count() { return this.past.reduce((n, v) => n + v.ops.length, 0) + this.visit.ops.length; }

  /** The visits in time order, this one last, with the empty past ones left out. */
  visits() { return [...this.past.filter((v) => v.ops.length || v.stages.length), this.visit]; }
  /** What is stored and copied: `x` (the full statements and bound values, for Explain) lives in memory for this visit only. */
  data() {
    const bare = ({ x, ...o }) => o;
    return { v: VERSION, visits: this.visits().map((v) => ({ ...v, ops: v.ops.map(bare) })) };
  }
  json() { return JSON.stringify(this.data()); }

  /** Oldest operations out until at most maxOps remain and the JSON fits maxBytes; this visit's newest operation always stays. */
  trim() {
    const drop = () => {
      const v = this.past.find((x) => x.ops.length);
      if (v) { v.ops.shift(); return true; }
      if (this.visit.ops.length > 1) { this.visit.ops.shift(); return true; }
      return false;
    };
    while (this.count() > this.maxOps && drop());
    this.past = this.past.filter((v) => v.ops.length);
    let guard = 0;
    while (this.json().length > this.maxBytes && guard++ < this.maxOps + 5 && drop());
    this.past = this.past.filter((v) => v.ops.length);
  }

  /** Write to storage; a refusal or a full quota is silent (the in-memory log goes on). Returns whether it was stored. */
  save() {
    try {
      this.storage?.setItem(KEY, this.json());
      return Boolean(this.storage);
    } catch { return false; }
  }

  /** Remove everything: stored log, earlier visits and this visit's operations. */
  clear() {
    try { this.storage?.removeItem(KEY); } catch { /* ignore */ }
    this.past = [];
    this.visit.ops = [];
  }
}

// ---------------------------------------------------------------------- EXPLAIN QUERY PLAN
export const PLAN_LINES = 12, PLAN_LINE = 160;  // what a stored plan keeps (it is saved with the log entry)
export const TIPS = {
  scan: "reads the whole table: every database page of it may be fetched",
  temp: "builds a sorted temporary copy: every matching row is read first",
};

/** The plan rows {id, parent, detail} as [depth, text] lines in plan order (a row is one level below its parent). */
export function planTree(rows) {
  const depth = new Map([[0, -1]]);
  return (rows || []).slice(0, PLAN_LINES).map((r) => {
    const d = (depth.get(r.parent) ?? -1) + 1;
    depth.set(r.id, d);
    return [d, String(r.detail).slice(0, PLAN_LINE)];
  });
}

/** Costly over HTTP: a plain full-table SCAN (not through a covering index, not a virtual table's own index, not a constant
 * row) or a temporary B-tree. Index and primary-key lookups, covering-index scans and FTS MATCH are not flagged. */
export function planWarning(detail) {
  const d = String(detail);
  if (/\bUSE TEMP B-TREE\b/i.test(d)) return { kind: "temp", tip: TIPS.temp };
  if (/^SCAN\b/.test(d) && !/\bUSING\b[^]*\bINDEX\b/.test(d) && !/\bVIRTUAL TABLE INDEX\b/.test(d) && !/\bCONSTANT ROWS?\b/.test(d)) {
    return { kind: "scan", tip: TIPS.scan };
  }
  return null;
}

/** A line for one operation in the log view. */
export function opLine(o) {
  const net = o.req ? `${plural(o.req, "request", "requests")}, ${kb(o.bytes)}` : "no network";
  const cache = [o.saved ? `${plural(o.saved, "database page", "database pages")} from the saved copy` : "", o.mem ? `${o.mem} page reads from memory` : ""].filter(Boolean).join(", ");
  return `${opWords(o.op)}${o.label ? ` \u201c${o.label}\u201d` : ""}: ${fmtMs(o.ms)}, ${net}${cache ? `, ${cache}` : ""}`;
}
