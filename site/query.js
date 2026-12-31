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
//   year:1976 year:1970..1985 year:2020..   source:corpus,fringe   kind:preprint   trust:refereed
//   is:lean has:lean   venue:"Acta Arithmetica"
// The filter operators and the result facets are one state (`filters`, below): splitQuery moves the operators of a
// typed query into it, the URL holds it as parameters (source=, kind=, trust=, year=, lean=, venue=, author=), and
// boxText writes it back as operators.
// User text only ever reaches FTS5 inside a quoted string, so no FTS5 operator can be smuggled in.
const MAP = /(?<![\p{L}\p{N}_.^/])(\d{1,3})\s*(?:\\,|\\cdot|\*|\u00b7)?\s*([xnm])\s*(\+|-|\\pm|\u00b1)\s*(\d{1,3})(?![\p{L}\p{N}_.])/gu;
const SIGN = { "+": "p", "-": "m", "\\pm": "pm", "\u00b1": "pm" };
export const FIELDS = { title: "title", author: "names", by: "names", name: "names", names: "names",
  text: "body", abstract: "body", body: "body" };
export const FILTERS = ["year", "source", "src", "kind", "trust", "status", "is", "has", "venue"];
/** trust labels a kind: operator may name (kind:refereed); everything else is a kind (subkind) such as paper or webpage. */
export const TRUSTS = ["refereed", "reviewed", "curated", "unreviewed", "ai-written", "lean-claimed", "internal"];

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
  const units = [], neg = [], filters = noFacets();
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
      addFilter(filters, field, value);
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

/** SQL conditions on the card table (alias c) for a filter state, or "" when there are none. Used only with a database
 * that has no facet table (web_schema < 4): lean, venue and author filters need it and are left out here. A string is
 * read as a query (its filter operators). */
export function filterSql(f) {
  const filters = typeof f === "string" ? parse(f).filters : f || noFacets();
  const out = [];
  const pad = (y) => String(Math.max(0, Math.min(9999, Number(y) || 0))).padStart(4, "0");
  if (filters.year) out.push(`substr(c.date, 1, 4) BETWEEN ${sqlString(pad(filters.year[0]))} AND ${sqlString(pad(filters.year[1]))}`);
  if (filters.source.length) out.push(`c.source IN (${filters.source.map(sqlString).join(", ")})`);
  if (filters.kind.length) {
    const ks = filters.kind.map(sqlString).join(", ");
    out.push(`(c.subkind IN (${ks}) OR c.kind IN (${ks}))`);
  }
  if (filters.trust.length) out.push(`c.trust IN (${filters.trust.map(sqlString).join(", ")})`);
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

// ---------------------------------------------------------------------- ranking and the search SQL
/** bm25 with the column weights (title, names, body, and from web_schema 4 the author surnames: an exact surname match
 * outranks a title that only mentions the name), times the build's rank tiers ([lo, hi, factor] rowid runs: AI-written
 * text and duplicate web pages down, the best-cited papers slightly up). Reads no row. */
export function rankSql(ctx = {}, col = "fts.rowid") {
  const bm = Number(ctx.schema) >= 4 ? "bm25(fts, 8.0, 3.0, 1.0, 6.0)" : "bm25(fts, 8.0, 3.0, 1.0)";
  const tiers = (ctx.tiers || []).filter((t) => Number(t[2]) !== 1);
  if (!tiers.length) return bm;
  const when = tiers.map(([lo, hi, f]) => `WHEN ${col} BETWEEN ${Number(lo)} AND ${Number(hi)} THEN ${Number(f)}`).join(" ");
  return `${bm} * CASE ${when} ELSE 1.0 END`;
}

/** The SQL a search runs, with every value written in (advanced mode shows exactly this and it runs as shown).
 * ctx: {classes, tiers, schema} from the bootstrap. limit null: every hit, in rank order (facet filtering). */
export function searchSql({ q, chosen, any = false, limit = 20, offset = 0, filt = filterSql(q) }, ctx = {}) {
  const expr = matchExpr(q, any ? "OR" : "AND");
  const page = limit === null ? "" : ` LIMIT ${Number(limit)} OFFSET ${Number(offset)}`;
  if (expr) {
    const where = rangeSql(ctx.classes || [], new Set(chosen), "fts.rowid");
    return `SELECT fts.rowid AS rid FROM fts${filt ? " JOIN card c ON c.rid = fts.rowid" : ""}\n` +
      `WHERE fts MATCH ${sqlString(expr)}\n  AND ${where}${filt ? `\n  AND ${filt}` : ""}\n` +
      `ORDER BY ${rankSql(ctx)}${page}`;
  }
  if (filt) {
    return `SELECT c.rid FROM card c\nWHERE ${rangeSql(ctx.classes || [], new Set(chosen), "c.rid")}\n  AND ${filt}\n` +
      `ORDER BY c.rid${page}`;
  }
  return "";
}

/** Every matching rowid in any category (no order, no row read): the set the per-category and facet counts run over. */
export function matchSql(q, any = false, filt = filterSql(q)) {
  const expr = matchExpr(q, any ? "OR" : "AND");
  if (expr) return `SELECT fts.rowid AS rid FROM fts${filt ? " JOIN card c ON c.rid = fts.rowid" : ""} WHERE fts MATCH ${sqlString(expr)}${filt ? ` AND ${filt}` : ""}`;
  return filt ? `SELECT c.rid FROM card c WHERE ${filt}` : "";
}

// ---------------------------------------------------------------------- author suggestions (backlog #564)
/** A typed word folded like webindex.surname: accents off, lower case, letters and digits only. */
export const surnameKey = (w) => String(w).normalize("NFKD").replace(/[\u0300-\u036f]/g, "").toLowerCase().replace(/[^a-z0-9]/g, "");

/** The bare one-word terms of a query that could be a surname: [{word as typed, key}], at most 4. None when the query
 * already asks a column (author:, title:, ...). */
export function surnameTerms(q) {
  const { units } = parse(q);
  if (units.flat().some((t) => t.col)) return [];
  const out = [];
  for (const m of (q || "").matchAll(/(?:^|\s)([\p{L}][\p{L}'\u2019-]+)(?=\s|$)/gu)) {
    const word = m[1];
    if (["OR", "AND", "NOT"].includes(word)) continue;
    const key = surnameKey(word);
    if (key.length > 1 && !out.some((t) => t.key === key)) out.push({ word, key });
  }
  return out.slice(0, 4);
}

/** The query with one bare word turned into an author: search. */
export function asAuthorQuery(q, word) {
  const esc = word.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  return String(q).replace(new RegExp(`(^|\\s)${esc}(?=\\s|$)`, "u"), `$1author:${word}`).trim();
}

// ---------------------------------------------------------------------- facets (backlog #563)
// Facet selections live in the query string: source=, kind=, trust= (comma lists), year=1970..1989, lean=1, author=
// (surname keys). Inside one facet the values are alternatives; facets combine with AND.
export const noFacets = () => ({ source: [], kind: [], trust: [], year: null, lean: "", venue: [], author: [] });
export const facetCount = (f) => (f ? f.source.length + f.kind.length + f.trust.length + f.venue.length + f.author.length +
  (f.year ? 1 : 0) + (f.lean ? 1 : 0) : 0);
const listOf = (v) => String(v || "").toLowerCase().split(",").map((x) => x.trim()).filter((x) => /^[\w.:-]+$/.test(x));
const add = (list, vals) => { for (const v of vals) if (!list.includes(v)) list.push(v); };

/** One filter operator into a filter state (year:1970..1985, source:a,b, kind:x, trust:x, is:lean, has:lean, venue:"..."). */
export function addFilter(f, field, value) {
  if (field === "year") {
    const y = String(value).match(/^(\d{4})?(?:(\.\.|-)(\d{4})?)?$/);
    if (y && (y[1] || y[3])) f.year = [Number(y[1] || 0), y[2] ? Number(y[3] || 9999) : Number(y[1])];
  } else if (field === "source" || field === "src") add(f.source, listOf(value));
  else if (field === "trust" || field === "status") add(f.trust, listOf(value));
  else if (field === "kind") {
    for (const v of listOf(value)) add(TRUSTS.includes(v) ? f.trust : f.kind, [v]);
  } else if ((field === "is" || field === "has") && String(value).toLowerCase() === "lean") {
    f.lean = field === "is" || f.lean === "is" ? "is" : "has";
  } else if (field === "venue") {
    const v = String(value).replace(/\s+/g, " ").trim();
    if (v && !f.venue.includes(v)) f.venue.push(v);
  }
  return f;
}

/** Both filter states in one: lists joined, the second's year and lean win. */
export function mergeFilters(a, b) {
  const out = noFacets();
  for (const f of [a, b]) {
    if (!f) continue;
    for (const k of ["source", "kind", "trust", "venue", "author"]) add(out[k], f[k] || []);
    if (f.year) out.year = f.year;
    if (f.lean) out.lean = f.lean;
  }
  return out;
}

/** A typed query as {text: the words, f: its filter operators as a filter state}. */
export function splitQuery(q) {
  const f = noFacets();
  const text = String(q || "").replace(TOKEN, (m, minus, rawField, phrase, word) => {
    const field = rawField?.toLowerCase();
    if (minus || !field || !FILTERS.includes(field)) return m;
    addFilter(f, field, phrase ?? word ?? "");
    return " ";
  }).replace(/\s+/g, " ").trim();
  return { text, f };
}

/** A filter state as operators for the search box (the author facet has none: author: searches the names column). */
export function filterOps(f) {
  if (!f) return "";
  const out = [];
  if (f.source.length) out.push(`source:${f.source.join(",")}`);
  if (f.kind.length) out.push(`kind:${f.kind.join(",")}`);
  if (f.trust.length) out.push(`trust:${f.trust.join(",")}`);
  if (f.year) out.push(`year:${yearText(f.year)}`);
  if (f.lean) out.push(`${f.lean}:lean`);
  for (const v of f.venue) out.push(/^[\w.-]+$/.test(v) ? `venue:${v}` : `venue:"${v.replace(/"/g, "")}"`);
  return out.join(" ");
}
export const boxText = (q, f) => [q, filterOps(f)].filter(Boolean).join(" ");
const yearText = (y) => (y[0] === y[1] ? String(y[0]) : `${y[0] || ""}..${y[1] >= 9999 ? "" : y[1]}`);

export function readFacets(p) {
  const f = noFacets();
  for (const k of ["source", "kind", "trust", "author"]) f[k] = listOf(p.get(k));
  if (p.get("year")) addFilter(f, "year", p.get("year"));
  const l = p.get("lean");
  f.lean = l === "is" ? "is" : l === "has" || l === "1" ? "has" : "";
  f.venue = (p.get("venue") || "").split("|").map((v) => v.replace(/\s+/g, " ").trim()).filter(Boolean);
  return f;
}

function writeFacets(f, p) {
  if (!f) return;
  for (const k of ["source", "kind", "trust"]) if (f[k].length) p.set(k, f[k].join(","));
  if (f.year) p.set("year", yearText(f.year));
  if (f.lean) p.set("lean", f.lean);
  if (f.venue.length) p.set("venue", f.venue.join("|"));
  if (f.author.length) p.set("author", f.author.join(","));
}

/** Decoded facet blob (webindex.facet_blob) -> {n, dims: {key: {codes, values?, labels?, base?}}}. */
export function decodeFacets(raw) {
  const view = new DataView(raw.buffer, raw.byteOffset, raw.byteLength);
  const hl = view.getUint32(0);
  const head = JSON.parse(new TextDecoder().decode(raw.subarray(4, 4 + hl)));
  let at = 4 + hl;
  const dims = {};
  for (const d of head.dims) {
    const len = head.n + 1;
    const bytes = raw.slice(at, at + len * d.bytes);
    dims[d.key] = { ...d, codes: d.bytes === 1 ? bytes : new Uint16Array(bytes.buffer, bytes.byteOffset, len) };
    at += len * d.bytes;
  }
  return { n: head.n, dims };
}

/** Selections as per-rowid tests: {dim: (rid) => bool} for every facet that has one. */
function tests(fx, f) {
  const out = {};
  const coded = (dim, vals) => {
    const d = fx.dims[dim];
    const want = new Set(vals.map((v) => d.values.indexOf(v) + 1).filter((c) => c > 0));
    return want;
  };
  for (const k of ["source", "kind", "trust"]) {
    if (f[k].length && fx.dims[k]) { const w = coded(k, f[k]); out[k] = (r) => w.has(fx.dims[k].codes[r]); }
  }
  if (f.author.length && fx.dims.author) {
    const w = coded("author", f.author), a = fx.dims.author.codes, b = fx.dims.author2.codes;
    out.author = (r) => w.has(a[r]) || w.has(b[r]);
  }
  if (f.year && fx.dims.year) {
    const base = fx.dims.year.base, y = fx.dims.year.codes, [lo, hi] = f.year;
    out.year = (r) => y[r] > 0 && y[r] + base >= lo && y[r] + base <= hi;
  }
  if (f.lean && fx.dims.lean) { const l = fx.dims.lean.codes, min = f.lean === "is" ? 2 : 1; out.lean = (r) => l[r] >= min; }
  if (f.venue.length && fx.dims.venue) {
    const d = fx.dims.venue, want = f.venue.map((v) => v.toLowerCase());
    const codes = new Set(d.values.map((v, i) => [v.toLowerCase(), i + 1]).filter(([v]) => want.some((w) => v.includes(w))).map(([, c]) => c));
    out.venue = (r) => codes.has(d.codes[r]);
  }
  return out;
}

/** Keep the rowids that pass every selection. */
export function facetFilter(fx, f, rids) {
  const t = Object.values(tests(fx, f));
  return t.length ? rids.filter((r) => t.every((fn) => fn(r))) : rids;
}

/** Live counts over a match: per category (every facet applied) and per facet value (inside the chosen categories, every
 * other facet applied: a facet's own choice never hides its alternatives). inRange(rid) says if a rowid is in a chosen
 * category; classOf(rid) names its category. */
export function facetCounts(fx, f, rids, inRange, classOf) {
  const t = tests(fx, f);
  const keys = Object.keys(t);
  const classes = {}, out = { source: {}, kind: {}, trust: {}, decade: {}, lean: { has: 0, is: 0, total: 0 }, venue: {}, author: {} };
  const bump = (o, k) => { o[k] = (o[k] || 0) + 1; };
  const d = fx.dims;
  for (const r of rids) {
    let fail = null, nfail = 0;
    for (const k of keys) if (!t[k](r)) { fail = k; if (++nfail > 1) break; }
    if (nfail === 0) bump(classes, classOf(r));
    if (nfail > 1 || !inRange(r)) continue;
    const ok = (k) => nfail === 0 || fail === k;
    if (ok("source") && d.source) bump(out.source, d.source.values[d.source.codes[r] - 1] ?? "");
    if (ok("kind") && d.kind) bump(out.kind, d.kind.values[d.kind.codes[r] - 1] ?? "");
    if (ok("trust") && d.trust) bump(out.trust, d.trust.values[d.trust.codes[r] - 1] ?? "");
    if (ok("year") && d.year && d.year.codes[r]) bump(out.decade, Math.floor((d.year.codes[r] + d.year.base) / 10) * 10);
    if (ok("lean") && d.lean) { out.lean.total++; if (d.lean.codes[r]) out.lean.has++; if (d.lean.codes[r] === 2) out.lean.is++; }
    if (ok("venue") && d.venue && d.venue.codes[r]) bump(out.venue, d.venue.values[d.venue.codes[r] - 1]);
    if (ok("author") && d.author) {
      const a = d.author.codes[r], b = d.author2.codes[r];
      if (a) bump(out.author, d.author.values[a - 1]);
      if (b && b !== a) bump(out.author, d.author.values[b - 1]);
    }
  }
  for (const k of ["source", "kind", "trust"]) delete out[k][""];
  return { classes, facets: out };
}

// ---------------------------------------------------------------------- page state <-> URL
// Pages are real paths (each a copy of the app shell, tools/farmhand_pages.py): ./ home, search/, record/, almanac/,
// about/. State is in the query string, defaults left out, keys in a fixed order; the hash is only for places in a page.
//   search/?q=<query>&in=<categories>&any=1&text=1&adv=1&sql=<SQL>&source=&kind=&trust=&year=&lean=1&author= (facets)   record/?id=<cid>[&q=&in=]   almanac/?show=<categories>&all=1
//   all: the Almanac also lists records its relevance floor hides;
//   in: ticked categories (comma list; absent = the defaults, empty = none); show: the Almanac's categories (absent =
//   every category but notes); db: another database URL (testing), kept on every page.
export const PAGES = ["search", "record", "almanac", "about"];

/** The page of a URL relative to the site root ("record/?id=x" -> "record"; "" for home). record/<id> (path style) is
 * read too: {page: "record", id}. */
export function locate(rel) {
  const path = String(rel || "").split(/[?#]/)[0];
  const m = path.match(/^([a-z]+)\/(.*)$/);
  if (!m || !PAGES.includes(m[1])) return { page: "", id: "" };
  if (m[1] === "record" && m[2]) return { page: "record", id: decodeURIComponent(m[2]) };
  return m[2] ? { page: "", id: "" } : { page: m[1], id: "" };
}
export const pageOf = (rel) => locate(rel).page;

/** State from a page and its query string; id: the record id from a path-style URL (record/<id>), which wins over ?id=.
 * Filter operators inside q (a typed query, an old link: ?q=lean year:2026..) move into the filter state f. */
export function readState(page, search, defaults, id = "") {
  const s = rawState(page, search, defaults, id);
  const { text, f } = splitQuery(s.q);
  return facetCount(f) ? { ...s, q: text, f: mergeFilters(s.f, f) } : s;
}

function rawState(page, search, defaults, id) {
  const p = new URLSearchParams(search);
  const c = p.get("in");
  const view = page === "almanac" || page === "about" ? page : "";
  return {
    q: view ? "" : p.get("q") || "", r: page === "record" ? id || p.get("id") || "" : "", v: view,
    // record/?rid=<n>&b=<build>: a link made before the record's id was known; the page resolves it (app.js resolveRid)
    rid: page === "record" && !id && !p.get("id") ? Math.max(0, Math.floor(Number(p.get("rid"))) || 0) : 0, b: p.get("b") || "",
    c: c === null || view ? [...defaults] : c.split(",").filter(Boolean),
    any: p.get("any") === "1", text: p.get("text") === "1", adv: p.get("adv") === "1", sql: p.get("sql") || "",
    db: p.get("db") || "", al: page === "almanac" && p.get("show") !== null ? p.get("show").split(",").filter(Boolean) : null,
    every: page === "almanac" && p.get("all") === "1",
    f: view ? noFacets() : readFacets(p),
  };
}

/** State -> a URL relative to the site root. recordStyle "query": record/?id=<id> (works on any static host);
 * "path": record/<id> (needs the host to answer record/* with record/index.html). */
export function writeState(s, defaults, recordStyle = "query") {
  const p = new URLSearchParams();
  const byRid = !s.r && s.rid > 0;
  const page = s.r || byRid ? "record" : s.v || (s.q || facetCount(s.f) ? "search" : "");
  const view = page === "almanac" || page === "about";
  const pathId = s.r && recordStyle === "path" ? encodeURIComponent(s.r).replace(/%3A/g, ":") : "";
  if (s.r && !pathId) p.set("id", s.r);
  if (byRid) { p.set("rid", String(s.rid)); if (s.b) p.set("b", s.b); }
  if (s.q && !view) p.set("q", s.q);
  const same = s.c.length === defaults.length && defaults.every((k) => s.c.includes(k));
  if (!same && !view) p.set("in", s.c.join(","));
  if (page === "almanac" && s.al) p.set("show", s.al.join(","));
  if (page === "almanac" && s.every) p.set("all", "1");
  if (page === "search") writeFacets(s.f, p);
  if (page === "search" || page === "") {
    if (s.any) p.set("any", "1");
    if (s.text) p.set("text", "1");
  }
  if (s.adv && !view) p.set("adv", "1");
  if (s.adv && s.sql && !view) p.set("sql", s.sql);
  if (s.db) p.set("db", s.db);
  const qs = p.toString().replace(/%2C/g, ",").replace(/%3A/g, ":").replace(/%2F/g, "/"); // legal in a query; easier to read
  return `${page ? `${page}/${pathId}` : "./"}${qs ? `?${qs}` : ""}`;
}

/** An old link (?q=&c=&r=&v=&al= at the root, #r=<cid>, #new) as the new URL, or null when it is not one. */
export function upgradeLegacy(search, hash, defaults, recordStyle = "query") {
  const p = new URLSearchParams(search);
  const h = String(hash || "").replace(/^#/, "");
  if (!["q", "c", "r", "v", "al"].some((k) => p.has(k)) && !h.startsWith("r=") && h !== "new") return null;
  const c = p.get("c");
  const v = h === "new" ? "almanac" : ["almanac", "about"].includes(p.get("v")) ? p.get("v") : "";
  const s = {
    q: p.get("q") || "", r: h.startsWith("r=") ? decodeURIComponent(h.slice(2)) : p.get("r") || "", v,
    c: c === null ? [...defaults] : c.split(",").filter(Boolean),
    any: p.get("any") === "1", text: p.get("text") === "1", adv: p.get("adv") === "1", sql: p.get("sql") || "",
    db: p.get("db") || "", al: p.get("al") ? p.get("al").split(",").filter(Boolean) : null,
  };
  if (s.r) s.v = "";
  return writeState(s, defaults, recordStyle);
}

// ---------------------------------------------------------------------- small page helpers (pure, tested in node)
/** A search for one author's name in the names column. */
export const authorQuery = (name) => `author:"${String(name).replace(/["\s]+/g, " ").trim()}"`;

const DIRECT = {
  "out cites": "cites", "in cites": "cited by", "out mentions": "mentions", "in mentions": "mentioned by",
  "out refs": "refers to", "in refs": "referred to by", "out bears_on": "bears on", "in bears_on": "borne on by",
  "out same_as": "same work", "in same_as": "same work", "out formalizes": "formalizes", "in formalizes": "formalized by",
  "out formalized_by": "formalized by", "in formalized_by": "formalizes", "out part_of": "part of", "in part_of": "has part",
  "out member_of": "member of", "in member_of": "has member",
};
const nameKey = (n) => String(n).normalize("NFKD").replace(/[\u0300-\u036f]/g, "").toLowerCase().replace(/[^a-z0-9]+/g, " ").trim();
const namesOf = (who) => String(who || "").replace(/\s+et al\.?$/, "").split(/\s*,\s*/).map(nameKey).filter((n) => n.length > 1);

/** Why a record is in another's Related list: short chips and the full sentence for a tooltip.
 * r: {via, w, ex: {title}?, direct: [[dir, rel], ...], who}; authors: the shown record's authors. */
export function relatedReasons(r, authors = []) {
  const chips = [], tip = [];
  for (const [dir, rel] of r.direct || []) {
    const label = DIRECT[`${dir} ${rel}`] || `${rel}${dir === "in" ? " (in)" : ""}`;
    if (!chips.some((c) => c.label === label)) chips.push({ code: `${dir}-${rel}`, label });
  }
  if (chips.length) tip.push(`Also linked directly (seen from this record: ${chips.map((c) => c.label).join(", ")}).`);
  const via = Number(r.via || 0);
  if (via > 0) {
    chips.push({ code: "co-cited", label: via > 1 ? `co-cited \u00d7${via}` : "co-cited" });
    tip.push(`Cited or mentioned together with this record by ${via === 1 ? "one record" : `${via} records`}${r.ex?.title ? `, e.g. ${r.ex.title}` : ""}.`);
  }
  const mine = new Set(authors.map(nameKey).filter((n) => n.length > 1));
  const shared = namesOf(r.who).filter((n) => mine.has(n));
  if (shared.length) {
    chips.push({ code: "same-author", label: "same author" });
    tip.push(`Shares ${shared.length > 1 ? "authors" : "an author"} with this record.`);
  }
  if (r.w) tip.push(`Weight ${r.w}: the sum over shared citers of 1/ln(1 + their number of links).`);
  return { chips, tip: tip.join(" ") };
}

/** The repository of a GitHub file URL ("owner/repo"), else "". */
export const repoOf = (url) => {
  const m = /^https?:\/\/(?:github\.com|raw\.githubusercontent\.com)\/([^/?#]+)\/([^/?#]+)\/(?:blob|raw|tree)?/i.exec(String(url || ""));
  return m ? `${m[1]}/${m[2]}`.toLowerCase() : "";
};
/** The file name at the end of a URL ("REPORT_JP.pdf"). */
export const fileOf = (url) => decodeURIComponent(String(url || "").split(/[?#]/)[0].split("/").filter(Boolean).at(-1) || "");

/** Hits of one page that are copies of an earlier hit fold into it (`copies` on the first): web pages of one site with
 * the same title, and files of one GitHub repository with the same title (the EN and JP PDFs of one report, #591).
 * Lean declarations never fold. The page, `./p farmhand search` and so the eval's web scope all run this. */
export function foldCopies(list) {
  const title = (c) => String(c.title || "").toLowerCase().replace(/\W+/g, " ").trim();
  const keyOf = (c) => {
    if (c.kind === "formal" || !title(c)) return "";
    const repo = repoOf(c.url);
    if (repo) return `repo|${repo}|${title(c)}`;
    return ["webpage", "repo-doc"].includes(c.subkind) ? `${c.source}|${title(c)}` : "";
  };
  const first = new Map(), out = [];
  for (const c of list) {
    const k = keyOf(c);
    if (k && first.has(k)) { first.get(k).copies.push(c); continue; }
    const row = { ...c, copies: [] };
    if (k) first.set(k, row);
    out.push(row);
  }
  return out;
}
