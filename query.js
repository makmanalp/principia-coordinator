// Pure query building, no DOM and no SQLite (tested with node in tests/test_webindex.py).
// The map spellings must fold the way principia/litkit/textfold.canon folds them at build time.
//
// The query language (also in site/llms.txt and the page's "Search syntax" panel):
//   words                 every word must match (porter-stemmed, accents folded)
//   "a phrase"            the words next to each other
//   terr*                 a prefix
//   a OR b                either (binds tighter than the implicit AND)
//   -word, NOT word       must not match
//   title: author: text:  look in one column (title; authors, Lean names, ids, tags; abstract or statement)
//   year:1976 year:1970..1985 year:2020..   source:corpus,fringe   kind:preprint
// User text only ever reaches FTS5 inside a quoted string, so no FTS5 operator can be smuggled in.
const MAP = /(?<![\p{L}\p{N}_.^/])(\d{1,3})\s*(?:\\,|\\cdot|\*|\u00b7)?\s*([xnm])\s*(\+|-|\\pm|\u00b1)\s*(\d{1,3})(?![\p{L}\p{N}_.])/gu;
const SIGN = { "+": "p", "-": "m", "\\pm": "pm", "\u00b1": "pm" };
export const FIELDS = { title: "title", author: "names", by: "names", name: "names", names: "names",
  text: "body", abstract: "body", body: "body" };
export const FILTERS = ["year", "source", "kind"];

export function canon(s) {
  let c = s.normalize("NFKD").toLowerCase().replace(/[\u0300-\u036f]/g, "")
    .replace(/[\u2010-\u2015\u2212]/g, "-").replace(/[\u2018\u2019\u02bc\u2032]/g, "'");
  c = c.replace(MAP, (_, a, _v, sign, b) => ` ${a}x${SIGN[sign] || "p"}${b} `);
  return c.replace(/\u221a|\\sqrt\b|\bsquare[\s-]+roots?\b/g, " sqrt ");
}

const TOKEN = /(-)?(?:([A-Za-z]+):)?(?:"([^"]*)"?|(\S+))/g;

/** The query as {units: [[term, ...OR-alternatives], ...], neg: [term], filters: {year, source, kind}}.
 * A term is {col, text, prefix}; col is an FTS column name or null. */
export function parse(q) {
  const units = [], neg = [], filters = { year: null, source: [], kind: [] };
  let or = false, not = false;
  for (const m of (q || "").replace(/[()]/g, " ").matchAll(TOKEN)) {
    const [, minus, rawField, phrase, word] = m;
    const field = rawField?.toLowerCase();
    if (!minus && !field && phrase === undefined) {
      if (word === "OR") { or = units.length > 0; continue; }
      if (word === "AND") continue;
      if (word === "NOT") { not = true; continue; }
    }
    const value = phrase ?? word ?? "";
    if (field && FILTERS.includes(field) && !minus) {
      if (field === "year") {
        const y = value.match(/^(\d{4})?(?:(\.\.)(\d{4})?)?$/);
        if (y && (y[1] || y[3])) filters.year = [y[1] || "0000", y[2] ? y[3] || "9999" : y[1]];
      } else filters[field].push(...value.toLowerCase().split(",").filter((v) => /^[\w.-]+$/.test(v)));
      continue;
    }
    const col = field && FIELDS[field] ? FIELDS[field] : null;
    let raw = field && !col ? `${rawField}:${value}` : value;
    let prefix = false;
    if (phrase === undefined && raw.length > 1 && raw.endsWith("*")) { prefix = true; raw = raw.replace(/\*+$/, ""); }
    const text = canon(raw).replace(/["*]/g, " ").replace(/\s+/g, " ").trim();
    if (!/[\p{L}\p{N}]/u.test(text)) { or = false; continue; }
    const term = { col, text, prefix };
    if (minus || not) neg.push(term);
    else if (or) units.at(-1).push(term);
    else units.push([term]);
    or = false; not = false;
  }
  return { units, neg, filters };
}

const fmt = (t) => `${t.col ? `${t.col} : ` : ""}"${t.text}"${t.prefix ? " *" : ""}`;

/** Each positive term as one FTS5 string (kept for callers that count words). */
export const terms = (q) => parse(q).units.flat().map(fmt);

/** The FTS5 MATCH expression; op joins the units ("OR" for the any-word fallback). "" when nothing positive. */
export function matchExpr(q, op = "AND") {
  const { units, neg } = parse(q);
  if (!units.length) return "";
  const pos = units.map((u) => (u.length > 1 ? `(${u.map(fmt).join(" OR ")})` : fmt(u[0]))).join(` ${op} `);
  return neg.length ? `(${pos})${neg.map((t) => ` NOT ${fmt(t)}`).join("")}` : pos;
}

/** Plain words to highlight in shown text (positive terms only). */
export const highlightWords = (q) =>
  [...new Set(parse(q).units.flat().flatMap((t) => t.text.split(" ").map((w) => (t.prefix ? `${w}*` : w))))]
    .filter((w) => w.length > 1);

export const sqlString = (s) => `'${String(s).replace(/'/g, "''")}'`;

/** SQL conditions on the card table (alias c) for the year/source/kind filters, or "" when there are none. */
export function filterSql(q) {
  const { filters } = parse(q);
  const out = [];
  if (filters.year) out.push(`substr(c.date, 1, 4) BETWEEN ${sqlString(filters.year[0])} AND ${sqlString(filters.year[1])}`);
  if (filters.source.length) out.push(`c.source IN (${filters.source.map(sqlString).join(", ")})`);
  if (filters.kind.length) {
    const ks = filters.kind.map(sqlString).join(", ");
    out.push(`(c.subkind IN (${ks}) OR c.kind IN (${ks}) OR c.trust IN (${ks}))`);
  }
  return out.join(" AND ");
}

/** The exact-id keys a query may be (DOI, arXiv id, note id, part id, Stacks tag, OEIS, Lean name), lowercased. */
export function idKeys(q) {
  const s = q.trim();
  const out = [];
  let m;
  if ((m = s.match(/^(?:https?:\/\/(?:dx\.)?doi\.org\/|doi:\s*)?(10\.\d{4,9}\/\S+)$/i))) out.push(m[1]);
  if ((m = s.match(/^(?:https?:\/\/arxiv\.org\/abs\/|arxiv:\s*)?(\d{4}\.\d{4,5}|[a-z-]+\/\d{7})(v\d+)?$/i))) out.push(m[1]);
  if (/^(n|lean)-[0-9a-f]{8,}$/i.test(s) || /^A\d{6}$/.test(s) || /^[0-9][0-9A-Z]{3}$/.test(s)) out.push(s);
  if (/^[\p{L}_][\p{L}\p{N}_'.]*$/u.test(s) && (/[_.]/.test(s) || /\p{Ll}\p{Lu}/u.test(s))) out.push(s);
  if (/^(?!https?:)[a-z]+:\S+$/i.test(s) && !/^(?:title|author|by|names?|text|abstract|body|year|source|kind):/i.test(s)) out.push(s);
  return [...new Set(out.map((x) => x.toLowerCase()))];
}

/** SQL for the chosen classes: rowids are grouped by class, so this never reads a row to filter. */
export function rangeSql(classes, chosen, col = "rowid") {
  const parts = classes.filter((c) => chosen.has(c.key) && c.n > 0).map((c) => `${col} BETWEEN ${Number(c.lo)} AND ${Number(c.hi)}`);
  return parts.length ? `(${parts.join(" OR ")})` : "0";
}

/** The class of a rowid, as a CASE expression (per-class counts in one pass). */
export function classCase(classes, col = "rowid") {
  return `CASE ${classes.filter((c) => c.n > 0).map((c) => `WHEN ${col} BETWEEN ${Number(c.lo)} AND ${Number(c.hi)} THEN ${sqlString(c.key)}`).join(" ")} END`;
}

// ---------------------------------------------------------------------- page state <-> query string
// q: the query; c: ticked categories (comma list, absent = the defaults); r: the record shown; v: almanac | about;
// db: another database URL (testing); any=1: any word; text=1: search text even when the query is an id; sql: the advanced-mode SQL (adv=1 shows it).
export function readState(search, defaults) {
  const p = new URLSearchParams(search);
  const c = p.get("c");
  return {
    q: p.get("q") || "", r: p.get("r") || "", v: p.get("v") || "",
    c: c === null ? [...defaults] : c.split(",").filter(Boolean),
    any: p.get("any") === "1", text: p.get("text") === "1", adv: p.get("adv") === "1", sql: p.get("sql") || "",
    db: p.get("db") || "",
  };
}

export function writeState(s, defaults) {
  const p = new URLSearchParams();
  if (s.q) p.set("q", s.q);
  const same = s.c.length === defaults.length && defaults.every((k) => s.c.includes(k));
  if (!same) p.set("c", s.c.join(","));
  if (s.r) p.set("r", s.r);
  if (s.v) p.set("v", s.v);
  if (s.any) p.set("any", "1");
  if (s.text) p.set("text", "1");
  if (s.adv) p.set("adv", "1");
  if (s.adv && s.sql) p.set("sql", s.sql);
  if (s.db) p.set("db", s.db);
  const out = p.toString();
  return out ? `?${out}` : "";
}
