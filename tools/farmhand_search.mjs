// Farmhand's search on a local copy of the web database, through the page's own code (site/engine.js, site/query.js).
// Usage: node tools/farmhand_search.mjs <unified_public.sqlite> <bootstrap.json> <query> [n] [categories,comma,list]
// Prints JSON {hits: [{rid, cid, title, who, date, source, trust, kind, subkind, url, copies?}], suggest: [...], total, sql}. Run it via `./p farmhand search`.
import { readFileSync } from "node:fs";
import { gunzipSync } from "node:zlib";
import { DatabaseSync } from "node:sqlite";
import { decodeFacets, foldCopies, splitQuery } from "../site/query.js";
import { exactRids, needsFacets, rankedRids, suggest } from "../site/engine.js";

const [dbPath, bootPath, query, nArg = "10", cats = "papers"] = process.argv.slice(2);
const db = new DatabaseSync(dbPath, { readOnly: true });
const boot = JSON.parse(readFileSync(bootPath, "utf8"));
const rows = (sql, bind = []) => db.prepare(sql).all(...bind).map((r) => ({ ...r }));
const env = { rows, ctx: { classes: boot.classes ?? [], tiers: boot.tiers ?? [], schema: Number(boot.web_schema || 0) }, fx: null };

const { text, f } = splitQuery(query);
const chosen = cats.split(",").filter(Boolean);
const limit = Number(nArg);
if (needsFacets(env, text, f)) {
  const blob = rows("SELECT data FROM facet WHERE part = 0")[0]?.data;
  if (blob) env.fx = decodeFacets(new Uint8Array(gunzipSync(blob)));
}
const exact = exactRids(env, text);
const got = rankedRids(env, { q: text, chosen, limit, f, exact });
const rids = [...exact, ...got.rids.filter((r) => !exact.includes(r))].slice(0, limit);
const card = (rid) => rows(
  "SELECT c.rid, d.cid, c.title, c.who, c.date, c.source, c.trust, c.kind, c.subkind, c.url FROM card c JOIN detail d USING (rid) WHERE c.rid = ?",
  [rid])[0];
// the page folds copies (same site + title, same repository + title) into one hit, so the eval sees what the page shows
const hits = foldCopies(rids.map(card).filter(Boolean)).map(({ copies, ...h }) =>
  copies.length ? { ...h, copies: copies.map((c) => ({ rid: c.rid, cid: c.cid, url: c.url })) } : h);
console.log(JSON.stringify({ hits, suggest: suggest(env, text), total: got.total, sql: got.sql }));
