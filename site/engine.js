// The search flow over any SQLite handle: the page's Worker (sqlite-wasm over HTTP ranges) and `./p farmhand search`
// (node:sqlite on a local file, tools/farmhand_search.mjs) run this same code, so the eval measures what the page shows.
// env: {rows(sql, bind) -> [{col: value}], ctx: {classes, tiers, schema}, fx: decoded facet blob or null}.
import { classCase, facetCount, facetCounts, facetFilter, filterOps, filterSql, idKeys, matchExpr, matchSql, mergeFilters,
  noFacets, parse, searchSql, sqlString, surnameTerms, terms } from "./query.js";

/** The filter state a call works with: the facets it was given plus any filter operators still inside q. */
export const filtersOf = (q, f) => mergeFilters(parse(q).filters, f || noFacets());

/** Every rowid in the chosen categories (a filter-only search: no words, only facets). */
const everyRid = (classes, chosen) => classes.filter((c) => chosen.includes(c.key) && c.n > 0)
  .flatMap((c) => Array.from({ length: c.hi - c.lo + 1 }, (_, i) => c.lo + i));

/** Records named by an exact identifier in the query (DOI, arXiv id, note id, Lean name, ...). */
export const exactRids = (env, q) => [...new Set(idKeys(q).flatMap((k) =>
  env.rows("SELECT rid FROM ids WHERE value = ? LIMIT 8", [k]).map((r) => r.rid)))];

/** Does this search need the facet table? (Then the caller loads env.fx first.) */
export const needsFacets = (env, q, f) => env.ctx.schema >= 4 && facetCount(filtersOf(q, f)) > 0;

/** The ranked rowids of one page of hits: {sql, rids, total (null when unknown), relaxed, few}. */
export function rankedRids(env, { q, chosen, limit = 20, offset = 0, any = false, f = null, exact = [] }) {
  const ff = filtersOf(q, f);
  const faceted = facetCount(ff) > 0 && env.fx;
  const words = Boolean(matchExpr(q));
  const run = (anyWord) => {
    if (!faceted) {
      const s = searchSql({ q, chosen, any: anyWord, limit, offset, filt: filterSql(ff) }, env.ctx);
      return [s, s ? env.rows(s).map((r) => r.rid) : [], null];
    }
    // every hit in rank order (or every record of the chosen categories), then the facets in memory: no row is read
    const s = words ? searchSql({ q, chosen, any: anyWord, limit: null, filt: "" }, env.ctx) : "";
    const all = facetFilter(env.fx, ff, s ? env.rows(s).map((r) => r.rid) : everyRid(env.ctx.classes, chosen));
    return [s || "-- every record of the ticked categories", all.slice(offset, offset + limit), all.length];
  };
  let [sql, rids, total] = run(any), relaxed = false;
  if (!rids.length && !any && !exact.length && terms(q).length > 1) {
    [sql, rids, total] = run(true);
    relaxed = true;
  }
  const few = !any && !relaxed && !offset && rids.length < 5 && terms(q).length > 1;
  if (faceted) sql = `${sql}\n-- then the filters (${filterOps(ff) || "author facet"}), in the page, from the facet table`;
  return { sql, rids, total, relaxed, few, more: total === null ? rids.length === limit : offset + limit < total };
}

/** "Did you mean author:Terras?": the bare words of the query that are the surname of 2+ papers' authors. */
export function suggest(env, q) {
  if (env.ctx.schema < 4) return [];
  const ts = surnameTerms(q);
  if (!ts.length) return [];
  const got = env.rows(`SELECT surname_norm AS k, display, n FROM author WHERE surname_norm IN (${ts.map(() => "?").join(",")}) ORDER BY n DESC`,
    ts.map((t) => t.key));
  return ts.map((t) => {
    const names = got.filter((r) => r.k === t.key);
    return { word: t.word, key: t.key, n: names.reduce((a, r) => a + r.n, 0), names: names.slice(0, 3).map((r) => [r.display, r.n]) };
  }).filter((s) => s.n >= 2);
}

/** How many records of every category (ticked or not) match, and with the facet table the facet counts over the chosen
 * categories: one pass over the match's rowids (the FTS doclist) and the facet codes, no rows read. */
export function countAll(env, { q, any = false, chosen = [], f = null }) {
  const ff = filtersOf(q, f);
  const classes = env.ctx.classes;
  if (!env.fx) {
    const expr = matchExpr(q, any ? "OR" : "AND");
    const filt = filterSql(ff);
    if (!expr && !filt) return {};
    const g = expr
      ? `SELECT ${classCase(classes, "fts.rowid")} AS k, count(*) AS n FROM fts${filt ? " JOIN card c ON c.rid = fts.rowid" : ""} ` +
        `WHERE fts MATCH ${sqlString(expr)}${filt ? ` AND ${filt}` : ""} GROUP BY k`
      : `SELECT ${classCase(classes, "c.rid")} AS k, count(*) AS n FROM card c WHERE ${filt} GROUP BY k`;
    return { classes: Object.fromEntries(env.rows(g).map((r) => [r.k, r.n])) };
  }
  const sql = matchSql(q, any, "");
  const rids = sql ? env.rows(sql).map((r) => r.rid) : everyRid(classes, classes.map((c) => c.key));
  const on = classes.filter((c) => chosen.includes(c.key) && c.n > 0);
  const live = classes.filter((c) => c.n > 0);
  const inRange = (r) => on.some((c) => r >= c.lo && r <= c.hi);
  const classOf = (r) => live.find((c) => r >= c.lo && r <= c.hi)?.key;
  const got = facetCounts(env.fx, ff, rids, inRange, classOf);
  const lab = env.fx.dims.author;
  got.authorLabels = Object.fromEntries(Object.keys(got.facets.author).map((k) => [k, lab.labels[lab.values.indexOf(k)] || k]));
  return got;
}
