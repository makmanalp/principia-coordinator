// Pure query building, no DOM and no SQLite (tested with node in tests/test_webindex.py).
// The map spellings must fold the way principia/litkit/textfold.canon folds them at build time.
const MAP = /(?<![\p{L}\p{N}_.^/])(\d{1,3})\s*(?:\\,|\\cdot|\*|\u00b7)?\s*([xnm])\s*(\+|-|\\pm|\u00b1)\s*(\d{1,3})(?![\p{L}\p{N}_.])/gu;
const SIGN = { "+": "p", "-": "m", "\\pm": "pm", "\u00b1": "pm" };

export function canon(s) {
  let c = s.normalize("NFKD").toLowerCase().replace(/[\u0300-\u036f]/g, "")
    .replace(/[\u2010-\u2015\u2212]/g, "-").replace(/[\u2018\u2019\u02bc\u2032]/g, "'");
  c = c.replace(MAP, (_, a, _v, sign, b) => ` ${a}x${SIGN[sign] || "p"}${b} `);
  return c.replace(/\u221a|\\sqrt\b|\bsquare[\s-]+roots?\b/g, " sqrt ");
}

/** Words and "quoted phrases" of a query, each as one FTS5 string (so no operator of FTS5 is ever read from user text). */
export function terms(q) {
  const out = [];
  for (const m of canon(q).matchAll(/"([^"]+)"|([^\s"]+)/g)) {
    const t = (m[1] ?? m[2]).replace(/"/g, " ").trim();
    if (/[\p{L}\p{N}]/u.test(t)) out.push(`"${t}"`);
  }
  return out;
}

export const matchExpr = (q, op = "AND") => terms(q).join(` ${op} `);

/** The exact-id keys a query may be (DOI, arXiv id, note id, part id, Stacks tag, OEIS, Lean name), lowercased. */
export function idKeys(q) {
  const s = q.trim();
  const out = [];
  let m;
  if ((m = s.match(/^(?:https?:\/\/(?:dx\.)?doi\.org\/|doi:\s*)?(10\.\d{4,9}\/\S+)$/i))) out.push(m[1]);
  if ((m = s.match(/^(?:https?:\/\/arxiv\.org\/abs\/|arxiv:\s*)?(\d{4}\.\d{4,5}|[a-z-]+\/\d{7})(v\d+)?$/i))) out.push(m[1]);
  if (/^(n|lean)-[0-9a-f]{8,}$/i.test(s) || /^A\d{6}$/.test(s) || /^[0-9][0-9A-Z]{3}$/.test(s)) out.push(s);
  if (/^[\p{L}_][\p{L}\p{N}_'.]*$/u.test(s) && (/[_.]/.test(s) || /\p{Ll}\p{Lu}/u.test(s))) out.push(s);
  if (/^(?!https?:)[a-z]+:\S+$/i.test(s)) out.push(s);
  return [...new Set(out.map((x) => x.toLowerCase()))];
}

/** SQL for the chosen classes: rowids are grouped by class, so this never reads a row to filter. */
export function rangeSql(classes, chosen) {
  const parts = classes.filter((c) => chosen.has(c.key) && c.n > 0).map((c) => `rowid BETWEEN ${Number(c.lo)} AND ${Number(c.hi)}`);
  return parts.length ? `(${parts.join(" OR ")})` : "0";
}
