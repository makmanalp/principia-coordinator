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

// ---------------------------------------------------------------------- page state <-> URL
// Pages are real paths (each a copy of the app shell, tools/farmhand_pages.py): ./ home, search/, record/, almanac/,
// about/. State is in the query string, defaults left out, keys in a fixed order; the hash is only for places in a page.
//   search/?q=<query>&in=<categories>&any=1&text=1&adv=1&sql=<SQL>   record/?id=<cid>[&q=&in=]   almanac/?show=<categories>&all=1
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

/** State from a page and its query string; id: the record id from a path-style URL (record/<id>), which wins over ?id=. */
export function readState(page, search, defaults, id = "") {
  const p = new URLSearchParams(search);
  const c = p.get("in");
  const view = page === "almanac" || page === "about" ? page : "";
  return {
    q: view ? "" : p.get("q") || "", r: page === "record" ? id || p.get("id") || "" : "", v: view,
    c: c === null || view ? [...defaults] : c.split(",").filter(Boolean),
    any: p.get("any") === "1", text: p.get("text") === "1", adv: p.get("adv") === "1", sql: p.get("sql") || "",
    db: p.get("db") || "", al: page === "almanac" && p.get("show") !== null ? p.get("show").split(",").filter(Boolean) : null,
    every: page === "almanac" && p.get("all") === "1",
  };
}

/** State -> a URL relative to the site root. recordStyle "query": record/?id=<id> (works on any static host);
 * "path": record/<id> (needs the host to answer record/* with record/index.html). */
export function writeState(s, defaults, recordStyle = "query") {
  const p = new URLSearchParams();
  const page = s.r ? "record" : s.v || (s.q ? "search" : "");
  const view = page === "almanac" || page === "about";
  const pathId = s.r && recordStyle === "path" ? encodeURIComponent(s.r).replace(/%3A/g, ":") : "";
  if (s.r && !pathId) p.set("id", s.r);
  if (s.q && !view) p.set("q", s.q);
  const same = s.c.length === defaults.length && defaults.every((k) => s.c.includes(k));
  if (!same && !view) p.set("in", s.c.join(","));
  if (page === "almanac" && s.al) p.set("show", s.al.join(","));
  if (page === "almanac" && s.every) p.set("all", "1");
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
