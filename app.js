// The page: routing and rendering. All record text goes in as text nodes, and only http(s) URLs become links.
import { DB_URL } from "./config.js";

const params = new URLSearchParams(location.search);
const dbUrl = new URL(params.get("db") || DB_URL, location.href);
const main = document.getElementById("main");
const input = document.getElementById("q");
const worker = new Worker("worker.js", { type: "module" });
const pending = new Map();
let nextId = 0, boot = null, ready = null, chosen = new Set(), current = 0;
const total = { requests: 0, bytes: 0 };

function call(op, args) {
  return new Promise((resolve, reject) => {
    pending.set(++nextId, { resolve, reject, op });
    worker.postMessage({ id: nextId, op, args });
  });
}
worker.onmessage = ({ data }) => {
  const p = pending.get(data.id);
  pending.delete(data.id);
  if (!data.ok) return p.reject(new Error(data.error));
  total.requests += data.stats.requests;
  total.bytes += data.stats.bytes;
  document.getElementById("net").textContent =
    ` · last ${p.op}: ${data.stats.requests} requests, ${kb(data.stats.bytes)}, ${Math.round(data.stats.ms)} ms · session ${kb(total.bytes)}`;
  p.resolve(data.result);
};
worker.onerror = (e) => show(el("p", { class: "error" }, `The search worker failed: ${e.message || "could not load"}`));

const kb = (n) => (n < 1e6 ? `${Math.round(n / 1e3)} kB` : `${(n / 1e6).toFixed(1)} MB`);
const safeUrl = (u) => (/^https?:\/\//i.test(u || "") ? u : null);

function el(tag, attrs = {}, ...kids) {
  const node = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) if (v !== null && v !== undefined) node.setAttribute(k, v);
  node.append(...kids.flat().filter((x) => x !== null && x !== undefined && x !== false && x !== ""));
  return node;
}
const show = (...nodes) => main.replaceChildren(...nodes.flat(Infinity).filter(Boolean));

function external(href, label) {
  return safeUrl(href) ? el("a", { href, target: "_blank", rel: "noopener noreferrer" }, label) : null;
}

/** Outbound link of an id target like doi:…, arxiv:…, principia:note:n-… */
function idLink(target) {
  const [scheme, ...rest] = target.split(":");
  const v = rest.join(":");
  const base = { doi: "https://doi.org/", arxiv: "https://arxiv.org/abs/", openalex: "https://openalex.org/",
    zenodo: "https://zenodo.org/records/", oeis: "https://oeis.org/", github: "https://github.com/" }[scheme];
  if (base) return external(base + encodeURI(v), target);
  return safeUrl(target) ? external(target, target) : el("span", {}, target);
}

function linkLabel(url) {
  const host = new URL(url).hostname.replace(/^www\./, "");
  if (host === "doi.org") return "DOI";
  if (host === "arxiv.org") return "arXiv";
  if (host.endsWith("principia-math.com")) return "Principia";
  return host === "github.com" ? (/\.lean/.test(url) ? "Lean file" : "GitHub") : host;
}

const KIND = (c) => [c.source, c.subkind || c.kind].filter(Boolean).join(" · ");

function card(c, note) {
  const title = el("a", { href: "#", class: "title" }, c.title || "(untitled)");
  title.addEventListener("click", async (e) => {
    e.preventDefault();
    await ready;
    location.hash = "r=" + encodeURIComponent(await call("cidOf", { rid: c.rid }));
  });
  return el("article", { class: "card" },
    el("div", { class: "meta" }, el("span", { class: "kind" }, KIND(c)), c.date ? el("span", {}, c.date) : null,
      note ? el("span", { class: "tag" }, note) : null),
    title,
    c.who ? el("div", { class: "who" }, c.who) : null,
    c.flags ? el("div", { class: "flag" }, c.flags) : null,
    c.snip ? el("p", { class: "snip" }, c.snip) : null,
    safeUrl(c.url) ? el("div", { class: "out" }, external(c.url, linkLabel(c.url))) : null);
}

const section = (title, items, render = card) =>
  items.length ? el("section", {}, el("h2", {}, title), items.map((c) => render(c))) : null;

function home() {
  show(
    el("p", { class: "quiet" }, `${boot.records.toLocaleString("en")} records, index of ${boot.built_at.slice(0, 10)}. `,
      `Text is shown where its licence allows; the rest is metadata with a link to the source.`),
    section("Newest papers and notes", boot.newest.slice(0, 10)),
    section("Most central papers (PageRank on the citation graph)", boot.top.slice(0, 10)));
}

async function doSearch(q, offset = 0, text = false, any = false) {
  const mine = ++current;
  if (!offset) show(el("p", { class: "quiet" }, "Searching…"));
  await ready;
  const res = await call("search", { q, chosen: [...chosen], offset, text, any });
  if (mine !== current) return;
  const more = res.more ? el("button", { class: "more" }, "More results") : null;
  more?.addEventListener("click", () => doSearch(q, offset + 20, text, any));
  const loose = res.few ? el("button", { class: "more" }, "Show records with any of the words") : null;
  loose?.addEventListener("click", () => doSearch(q, 0, true, true));
  const too = res.idOnly ? el("button", { class: "more" }, "Also search the text for this") : null;
  too?.addEventListener("click", () => doSearch(q, 0, true));
  const nodes = [
    res.relaxed ? el("p", { class: "quiet" }, "No record has every word; showing records with any of them.") : null,
    section("Exact id", res.exact, (c) => card(c, "exact")),
    ...res.hits.map((c) => card(c)),
    !res.exact.length && !res.hits.length && !offset
      ? el("p", { class: "quiet" }, "Nothing found. Try fewer words, or tick more boxes above.") : null,
    more, too, loose,
  ].filter(Boolean);
  if (offset) { main.querySelector("button.more")?.remove(); main.append(...nodes); } else show(nodes);
  document.body.dataset.done = "1";
}

const REL = {
  out: { mentions: "Mentions", cites: "Cites", refs: "Refers to", same_as: "Same work", formalized_by: "Formalized by",
    formalizes: "Formalizes", member_of: "Member of", part_of: "Part of", bears_on: "Bears on", bridges: "Bridges" },
  in: { mentions: "Mentioned by", cites: "Cited by", refs: "Referred to by", same_as: "Same work", formalized_by: "Formalizes",
    formalizes: "Formalized by", member_of: "Has members", part_of: "Has parts", bears_on: "Borne on by", bridges: "Bridged by" },
};

async function doRecord(cid) {
  const mine = ++current;
  show(el("p", { class: "quiet" }, "Loading record…"));
  await ready;
  const r = await call("record", { cid });
  if (mine !== current) return;
  if (!r) return show(el("p", {}, "No record with that id."));
  const d = r.detail, c = r.card;
  const json = (s, dflt) => (s ? JSON.parse(s) : dflt);
  const extra = json(d.extra, {}), ids = json(d.ids, {});
  const idLinks = Object.entries(ids).flatMap(([s, vs]) => vs.map((v) => idLink(`${s}:${v}`)));
  const groups = new Map();
  for (const [dir, list] of [["out", r.out], ["in", r.in]]) {
    for (const g of list) {
      const label = REL[dir][g.rel] || `${g.rel} (${dir})`;
      const got = groups.get(label) ?? groups.set(label, { total: 0, cards: new Map() }).get(label);
      got.total = Math.max(got.total, g.total);
      for (const x of g.cards) got.cards.set(x.rid, x);
    }
  }
  show(
    el("article", { class: "record" },
      el("div", { class: "meta" }, el("span", { class: "kind" }, KIND(c)), c.date ? el("span", {}, c.date) : null,
        c.status && c.status !== "n/a" ? el("span", {}, c.status) : null, c.trust ? el("span", {}, c.trust) : null),
      el("h2", {}, c.title),
      json(d.authors, []).length ? el("div", { class: "who" }, json(d.authors, []).join(", ")) : null,
      c.flags ? el("div", { class: "flag" }, c.flags) : null,
      d.body ? el("p", { class: "body" }, d.body) : null,
      extra.module ? el("p", { class: "quiet" }, `${extra.repo || ""} ${extra.module}${extra.line ? `:${extra.line}` : ""}`) : null,
      el("div", { class: "out" }, safeUrl(c.url) ? external(c.url, linkLabel(c.url)) : null, idLinks),
      el("p", { class: "quiet id" }, `Record id: ${d.cid}`)),
    section("Related (cited or mentioned together)", r.related),
    ...[...groups].map(([label, g]) => section(`${label} (${g.total})`, [...g.cards.values()])),
    json(d.external, []).length
      ? el("section", {}, el("h2", {}, "Links outside the index"),
        el("ul", {}, json(d.external, []).map(([rel, t]) => el("li", {}, `${rel}: `, idLink(t))))) : null);
  document.body.dataset.done = "1";
}

async function doNew() {
  const mine = ++current;
  const until = boot.built_at.slice(0, 10);
  const since = new Date(Date.parse(until) - 7 * 864e5).toISOString().slice(0, 10);
  show(el("p", { class: "quiet" }, "Loading…"));
  await ready;
  const list = await call("recent", { chosen: [...chosen], since, until: until + "~" });
  if (mine !== current) return;
  show(list.length
    ? [el("p", { class: "quiet" }, `Dated ${since} or later, newest first.`), list.map((g) => section(g.label, g.cards))]
    : el("p", { class: "quiet" }, "Nothing dated in the last week in the ticked boxes."));
  document.body.dataset.done = "1";
}

function route() {
  const h = location.hash.slice(1);
  let p;
  if (h.startsWith("r=")) p = doRecord(decodeURIComponent(h.slice(2)));
  else if (h === "new") p = doNew();
  else if (input.value.trim()) p = doSearch(input.value.trim());
  else { current++; return home(); }
  p.catch((e) => show(el("p", { class: "error" }, `Could not read the index: ${e.message}`)));
}

function checkboxes() {
  const box = document.getElementById("classes");
  for (const c of boot.classes) {
    const input_ = el("input", { type: "checkbox", value: c.key });
    input_.checked = c.default;
    if (c.default) chosen.add(c.key);
    input_.addEventListener("change", () => {
      input_.checked ? chosen.add(c.key) : chosen.delete(c.key);
      if (!location.hash.startsWith("#r=")) route();
    });
    box.append(el("label", {}, input_, `${c.label} `, el("span", { class: "n" }, c.n.toLocaleString("en"))));
  }
}

/** The bootstrap next to the database, then the database. HF tags each upload with its version: prefer that fixed file, so a
 * nightly replacement can't change pages under an open tab; fall back to the address as given. */
async function start() {
  const bootUrl = new URL("bootstrap.json", dbUrl);
  const load = async () => {
    const r = await fetch(bootUrl, { cache: "no-cache" });
    if (!r.ok) throw new Error(`bootstrap.json: HTTP ${r.status}`);
    return r.json();
  };
  boot = await load();
  checkboxes();
  const open = async () => {
    const pinned = /\/resolve\/main\//.test(dbUrl.href) && /^[\w.-]+$/.test(boot.version)
      ? dbUrl.href.replace("/resolve/main/", `/resolve/${boot.version}/`) : null;
    try {
      if (pinned) return await call("open", { dbUrl: pinned, boot });
    } catch (e) { console.warn("pinned version unavailable", e); }
    return call("open", { dbUrl: dbUrl.href, boot });
  };
  ready = open().catch(async (e) => {
    if (e.message !== "stale-bootstrap") throw e;
    boot = await load();
    return open();
  });
  ready.then(() => { document.getElementById("status").textContent = "Index ready"; },
    (e) => show(el("p", { class: "error" }, `Could not open the database: ${e.message}`)));
  input.value = params.get("q") || "";
  route();
}

document.getElementById("form").addEventListener("submit", (e) => {
  e.preventDefault();
  const q = input.value.trim();
  const u = new URL(location.href);
  q ? u.searchParams.set("q", q) : u.searchParams.delete("q");
  u.hash = "";
  history.pushState(null, "", u);
  route();
});
addEventListener("hashchange", route);
addEventListener("popstate", () => { input.value = new URLSearchParams(location.search).get("q") || ""; route(); });
start().catch((e) => show(el("p", { class: "error" }, `Could not load the index: ${e.message}`)));
