// "Analyze" in stats for nerds: what one statement cost when it was run again (worker.js `analyze`), as plain words.
// DOM-free so node tests can run it. Page numbers are database pages, 1-based like the bootstrap's `prefetch` runs.
import { fmtMs, kb } from "./progress.js";

/** Where a database page came from, as the worker names it: fetched during the run, or already in memory since the
 * start-up fetch, an earlier statement of this visit, or the saved copy of an earlier visit. */
export const SRC = { n: "fetched now", b: "at start-up", e: "earlier this visit", s: "saved copy" };
export const MAX_RANGES = 60;     // page ranges shown (the count of the rest is shown beside)
export const MAX_ROWS_NOTE = 10_000;

const plural = (n, one, many) => `${n} ${n === 1 ? one : many}`;

/** The build's page -> b-tree map (bootstrap.json `btrees`: [[name, firstPage, pageCount], ...]) made searchable, or null
 * when the build has none or it is malformed. */
export function normMap(btrees) {
  if (!Array.isArray(btrees) || !btrees.length || btrees.length > 5000) return null;
  const runs = [];
  for (const r of btrees) {
    if (!Array.isArray(r) || typeof r[0] !== "string" || !Number.isInteger(r[1]) || !Number.isInteger(r[2]) || r[1] < 1 || r[2] < 1) return null;
    runs.push({ name: r[0], first: r[1], last: r[1] + r[2] - 1 });
  }
  runs.sort((a, b) => a.first - b.first);
  return runs;
}

/** The b-tree (table or index) owning `page`, or null when the map does not cover it. */
export function treeOf(map, page) {
  if (!map) return null;
  let lo = 0, hi = map.length - 1;
  while (lo <= hi) {
    const mid = (lo + hi) >> 1, r = map[mid];
    if (page < r.first) hi = mid - 1;
    else if (page > r.last) lo = mid + 1;
    else return r.name;
  }
  return null;
}

/** Sorted [page, src] -> runs {from, to, src, tree}: a run ends where pages are not consecutive, the source or the b-tree changes. */
export function pageRuns(pages, map = null) {
  const out = [];
  for (const [p, src] of pages || []) {
    const tree = treeOf(map, p), last = out.at(-1);
    if (last && last.to === p - 1 && last.src === src && last.tree === tree) last.to = p;
    else out.push({ from: p, to: p, src, tree });
  }
  return out;
}

export const rangeText = (r) => (r.from === r.to ? String(r.from) : `${r.from}\u2013${r.to}`);

/** Per b-tree: {tree, pages, by: {src: n}} in order of most pages first; "unknown" without a map. */
export function byTree(pages, map = null) {
  const g = new Map();
  for (const [p, src] of pages || []) {
    const tree = treeOf(map, p) || "unknown";
    const e = g.get(tree) || { tree, pages: 0, by: {} };
    e.pages++;
    e.by[src] = (e.by[src] || 0) + 1;
    g.set(tree, e);
  }
  return [...g.values()].sort((a, b) => b.pages - a.pages || a.tree.localeCompare(b.tree));
}

/** The pages by source: {n, b, e, s}. */
export function bySource(pages) {
  const c = { n: 0, b: 0, e: 0, s: 0 };
  for (const [, src] of pages || []) if (src in c) c[src]++;
  return c;
}

/** Why Analyze cannot run on this statement, or null when it can. `kept` = the full statement text is in memory (this visit only). */
export function analyzeBlock(fullSql, kept) {
  if (!kept || !fullSql) return "the full statement is only kept for this visit";
  if (!/^\s*(select|with)\b/i.test(fullSql)) return "only SELECT statements can be analyzed";
  return null;
}

/** "58 rows · 3.9 ms · 14 database pages: 2 fetched now (16 kB, 1 request), 12 already in memory · 1 sort" (from a digest) */
export function summaryLine(d) {
  const c = d.src, mem = d.total - c.n;
  const parts = [`${plural(d.rows, "row", "rows")}${d.truncated ? "+" : ""}`, fmtMs(d.ms.all)];
  const bytes = d.reqs.reduce((a, q) => a + q[2], 0);
  const got = [];
  if (c.n) got.push(`${c.n} fetched now (${kb(bytes)}, ${plural(d.reqs.length, "request", "requests")})`);
  if (mem) got.push(`${mem} already in memory`);
  parts.push(`${plural(d.total, "database page", "database pages")}${got.length ? `: ${got.join(", ")}` : ""}`);
  const k = d.counters || {};
  if (k.sort) parts.push(plural(k.sort, "sort", "sorts"));
  if (k.fullscan) parts.push(`${k.fullscan.toLocaleString("en")} full-scan steps`);
  if (d.stopped) parts.push(`stopped: ${d.stopped}`);
  return parts.join(" \u00b7 ");
}

/** What a cold visit would fetch for this statement, roughly: every touched page that did not come with the start-up fetch
 * (the saved copy and earlier fetches came over the network once). Read-ahead can make the real fetch a little larger. */
export function coldPages(pages) {
  const c = bySource(pages);
  return c.n + c.e + c.s;
}

export const MAX_STORED_RUNS = 400;

/** The worker's reply -> what the page keeps and shows (and copies as JSON): the page list becomes counts, b-tree groups
 * and ranges. `map` is normMap(bootstrap.btrees) or null. */
export function digest(r, map = null) {
  const runs = pageRuns(r.pages, map);
  const d = {
    rows: r.rows, columns: r.columns, truncated: Boolean(r.truncated), stopped: r.stopped || null, ms: r.ms, counters: r.counters || {},
    reqs: (r.reqs || []).slice(0, 200), scanstatus: Boolean(r.scanstatus), pageSize: r.pageSize, total: r.pages.length, src: bySource(r.pages),
    cold: coldPages(r.pages), trees: byTree(r.pages, map), mapped: Boolean(map), runs: runs.slice(0, MAX_STORED_RUNS), runsN: runs.length,
  };
  d.summary = summaryLine(d);
  return d;
}

/** The counters under "Engine counters": [label, value, what it means]. */
export function counterRows(k) {
  const n = (v) => (typeof v === "number" ? v.toLocaleString("en") : "\u2013");
  return [
    ["Full-scan steps", n(k.fullscan), "rows stepped past in a plain table scan (index lookups do not count)"],
    ["Sorts", n(k.sort), "times the engine sorted rows in a temporary b-tree"],
    ["Automatic indexes", n(k.autoindex), "rows put into a throw-away index built for this statement"],
    ["Engine steps", n(k.vmstep), "bytecode instructions executed"],
    ["Re-prepares", n(k.reprep), "times the statement had to be recompiled"],
    ["Runs", n(k.run), "times the statement was run"],
    ["Memory", typeof k.mem === "number" ? kb(k.mem) : "\u2013", "approximate memory held by the statement"],
  ];
}

/** The timing rows. */
export function timingRows(ms) {
  return [["Compile (prepare)", fmtMs(ms.prepare)], ["Until the first row", fmtMs(ms.first)], ["All rows", fmtMs(ms.all)]];
}

/** The short line kept with the log entry (localStorage), bounded. */
export const keptSummary = (d) => String(d.summary).slice(0, 240);
