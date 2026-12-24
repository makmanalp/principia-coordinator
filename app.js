// The page: state (all of it in the query string), routing and rendering. Record text goes in as text nodes or through
// md.js (DOM only); only http(s) URLs become links.
import { DB_URL } from "./config.js";
import { highlightWords, readState, writeState } from "./query.js";
import { render as rich, wordsRegex } from "./md.js";

const FEED = "https://raw.githubusercontent.com/makmanalp/principia-coordinator/main/work/feed/atom.xml";
const PROJECT = "https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5";
const HF = "https://huggingface.co/datasets/principia-math/collatz-knowledge-graph";
const REPO = "https://github.com/makmanalp/principia-coordinator";

const main = document.getElementById("main");
const input = document.getElementById("q");
const worker = new Worker("worker.js", { type: "module" });
const pending = new Map();
let nextId = 0, boot = null, meta = {}, ready = null, current = 0, defaults = [], state = null, lastSql = "";
const total = { requests: 0, bytes: 0 };

// ---------------------------------------------------------------------- worker calls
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
    `Last ${p.op}: ${data.stats.requests} requests, ${kb(data.stats.bytes)}, ${Math.round(data.stats.ms)} ms. Session: ${kb(total.bytes)}.`;
  p.resolve(data.result);
};
worker.onerror = (e) => show(el("p", { class: "error" }, `The search worker failed: ${e.message || "could not load"}`));

// ---------------------------------------------------------------------- small helpers
const kb = (n) => (n < 1e6 ? `${Math.round(n / 1e3)} kB` : `${(n / 1e6).toFixed(1)} MB`);
const safeUrl = (u) => (/^https?:\/\//i.test(u || "") ? u : null);
const fmtN = (n) => Number(n || 0).toLocaleString("en");
const json = (s, dflt) => { try { return s ? JSON.parse(s) : dflt; } catch { return dflt; } };

function el(tag, attrs = {}, ...kids) {
  const node = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (v === null || v === undefined || v === false) continue;
    if (k.startsWith("on")) node.addEventListener(k.slice(2), v);
    else node.setAttribute(k, v === true ? "" : v);
  }
  node.append(...kids.flat(Infinity).filter((x) => x !== null && x !== undefined && x !== false && x !== ""));
  return node;
}
const show = (...nodes) => { main.replaceChildren(...nodes.flat(Infinity).filter(Boolean)); };
const external = (href, label, cls) =>
  safeUrl(href) ? el("a", { href, target: "_blank", rel: "noopener noreferrer", class: cls }, label) : null;
const done = () => { document.body.dataset.done = "1"; };

/** "2026-12-24T06:14:39Z" -> "24 Dec 2026, 06:14 UTC"; a plain date or year stays as it is. */
function when(s) {
  if (!s) return "";
  const m = String(s).match(/^(\d{4})-(\d{2})-(\d{2})(?:T(\d{2}):(\d{2}))?/);
  if (!m) return String(s);
  const mon = "Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec".split(" ")[Number(m[2]) - 1];
  return `${Number(m[3])} ${mon} ${m[1]}${m[4] ? `, ${m[4]}:${m[5]} UTC` : ""}`;
}

// ---------------------------------------------------------------------- state <-> URL
function go(patch, { replace = false } = {}) {
  state = { ...state, ...patch };
  const url = location.pathname + writeState(state, defaults);
  (replace ? history.replaceState : history.pushState).call(history, null, "", url);
  route();
}
const href = (patch) => location.pathname + writeState({ ...state, any: false, text: false, ...patch }, defaults);
function navLink(patch, label, cls) {
  return el("a", { href: href(patch), class: cls, onclick: (e) => {
    if (e.metaKey || e.ctrlKey || e.shiftKey || e.button) return;
    e.preventDefault();
    go({ any: false, text: false, ...patch });
  } }, label);
}
const recordPatch = (cid) => ({ r: cid, v: "" });

// ---------------------------------------------------------------------- attribute chips (shape + colour + word)
const SOURCE = { corpus: "Collatz corpus", fringe: "Nearby literature", ccc: "ccchallenge", erd: "Erdős problems",
  stacks: "Stacks Project", fc: "Formal Conjectures", atlas: "Approach atlas", notes: "Principia notes",
  parts: "Principia parts", work: "Project repo", github: "GitHub", oam: "openai/math", md: "mathdiscoveries",
  sc: "solved-conjectures", aac: "AAC Lean cards", rst: "rStation", pa: "ProofAtlas", reservoir: "Reservoir",
  missing: "Cited, not held", oeis: "OEIS", fm: "anthropics/formal-math" };

function kindChip(c) {
  const sub = c.subkind || "";
  let k;
  if (c.source === "notes") k = ["note", "\u25cf", "Note"];
  else if (c.source === "parts") k = ["part", "\u25d7", "Part"];
  else if (c.source === "work") k = ["file", "\u25ac", sub === "lean-file" ? "Lean file" : "Repo file"];
  else if (c.source === "fc") k = ["conj", "\u25b2", "Conjecture"];
  else if (c.source === "atlas") k = ["atlas", "\u2726", sub === "family" ? "Atlas family" : "Atlas row"];
  else if (c.kind === "formal") k = ["lean", "\u25c6", sub === "package" ? "Lean package" : "Lean"];
  else if (c.kind === "statement") k = ["stmt", "\u25c7", sub ? sub[0].toUpperCase() + sub.slice(1) : "Statement"];
  else if (["paper", "preprint", "manuscript"].includes(sub)) k = ["paper", "\u25a0", sub === "manuscript" ? "Manuscript" : "Paper"];
  else k = ["web", "\u25cb", sub === "repo-doc" ? "Repository" : "Web page"];
  return el("span", { class: `chip kind k-${k[0]}`, title: `Kind: ${sub || c.kind || ""}` }, el("i", { "aria-hidden": "true" }, k[1]), k[2]);
}

const TRUST = {
  refereed: ["ok", "\u2713", "Peer-reviewed"], reviewed: ["ok", "\u2713", "Reviewed"], curated: ["ok", "\u2713", "Curated"],
  preprint: ["pre", "\u223c", "Preprint"], unreviewed: ["unrev", "?", "Unreviewed"], "ai-written": ["ai", "\u270e", "AI-written"],
  "lean-claimed": ["pre", "\u25c6", "Lean, claimed"], internal: ["proj", "\u2302", "Project"],
};
function statusChips(c) {
  const out = [];
  const t = TRUST[c.trust];
  if (t) out.push(el("span", { class: `chip st s-${t[0]}`, title: `Status: ${c.trust}` }, el("i", { "aria-hidden": "true" }, t[1]), t[2]));
  if (c.status && !["n/a", "", null].includes(c.status) && c.status !== c.trust) {
    out.push(el("span", { class: "chip st s-plain", title: "Status as the source gives it" }, c.status));
  }
  if (c.flags) out.push(el("span", { class: "chip st s-flag", title: "Flag" }, el("i", { "aria-hidden": "true" }, "\u2691"), c.flags));
  return out;
}
const sourceChip = (c) => el("span", { class: "chip src", title: `Source: ${c.source}` }, SOURCE[c.source] || c.source);
const chips = (c) => el("div", { class: "chips" }, kindChip(c), statusChips(c), sourceChip(c), c.date ? el("span", { class: "date" }, when(c.date)) : null);

function linkLabel(url) {
  const host = new URL(url).hostname.replace(/^www\./, "");
  if (host === "doi.org") return "DOI";
  if (host === "arxiv.org") return "arXiv";
  if (host === "openalex.org") return "OpenAlex";
  if (host.endsWith("principia-math.com")) return /notes\?note=/.test(url) ? "Note on Principia" : "Principia";
  return host === "github.com" ? (/\.lean/.test(url) ? "Lean source" : "GitHub") : host;
}

// ---------------------------------------------------------------------- snippets
/** A window of the text around the first query word, about two lines. */
function snippetOf(text, words, width = 230) {
  const flat = String(text || "").replace(/\s+/g, " ").trim();
  if (!flat) return "";
  const re = wordsRegex(words);
  const m = re ? re.exec(flat) : null;
  if (!m || m.index < width / 3) return flat.length > width ? `${flat.slice(0, width).replace(/\s+\S*$/, "")} \u2026` : flat;
  let start = flat.lastIndexOf(" ", m.index - Math.floor(width / 3));
  start = start < 0 ? 0 : start + 1;
  const piece = flat.slice(start, start + width);
  return `\u2026 ${start + width < flat.length ? `${piece.replace(/\s+\S*$/, "")} \u2026` : piece}`;
}

// ---------------------------------------------------------------------- result rows
function card(c, { note, words } = {}) {
  const title = el("a", { href: "#", class: "title", "data-rid": c.rid, onclick: async (e) => {
    if (e.metaKey || e.ctrlKey || e.shiftKey) return;
    e.preventDefault();
    const cid = title.dataset.cid || (await call("cidOf", { rid: c.rid }));
    go(recordPatch(cid));
  } }, rich(c.title || "(untitled)", { inline: true, words }));
  const snip = c.snip ? el("div", { class: "snip" }, rich(snippetOf(c.snip, words), { inline: true, words })) : null;
  return el("article", { class: "card", "data-rid": c.rid },
    chips(c),
    note ? el("span", { class: "tag" }, note) : null,
    title,
    c.who ? el("div", { class: "who" }, c.who) : null,
    snip,
    safeUrl(c.url) ? el("div", { class: "out" }, external(c.url, linkLabel(c.url))) : null);
}

/** After the rows are shown: the fuller public text of each hit (for the snippet) and its permalink. */
async function enrich(rows, words, mine) {
  const rids = rows.map((c) => c.rid);
  if (!rids.length) return;
  const got = await call("bodies", { rids });
  if (mine !== current) return;
  for (const c of rows) {
    const node = main.querySelector(`article.card[data-rid="${c.rid}"]`);
    if (!node) continue;
    const body = got[c.rid]?.body;
    if (got[c.rid]?.cid) {
      const a = node.querySelector("a.title");
      a.dataset.cid = got[c.rid].cid;
      a.href = href(recordPatch(got[c.rid].cid));
    }
    if (!body) continue;
    const snip = el("div", { class: "snip" }, rich(snippetOf(body, words), { inline: true, words }));
    const old = node.querySelector(".snip");
    old ? old.replaceWith(snip) : node.querySelector(".who, a.title").after(snip);
  }
}

// ---------------------------------------------------------------------- categories
const GROUPS = [
  ["Outside literature and libraries", ["papers", "conjectures", "statements", "lean"]],
  ["The Principia Collatz project", ["notes", "atlas", "project"]],
];
const INFO = {
  papers: "Papers, preprints, books and web pages on the 3x+1 problem and nearby mathematics: the Collatz corpus (OpenAlex), its citation neighbourhood, ccchallenge, Erdős-problems library entries, AI-lab manuscripts and GitHub repositories. Abstracts where their licence allows.",
  conjectures: "Formal Conjectures (google-deepmind/formal-conjectures): Lean statements of open problems, with their docstrings.",
  statements: "Statements from outside libraries: Stacks Project tags (titles and links only), mathdiscoveries.org and solved-conjectures results, AAC Lean result cards, Erdős-problems claims, OEIS sequences.",
  lean: "Lean declarations and packages: AxiomMath's Stacks formalisation (name, module, line; links to the source), AAC Lean files, Reservoir packages, and Lean files of this project's repo.",
  notes: "Research notes posted on the Principia Collatz project, by people and their agents. Title, author, date and a lead of one or two sentences; the full note is on Principia.",
  atlas: "The approach atlas of the Principia project: sufficient conditions, estimates and rated steps toward the conjecture, with families grouping them. Statement text shared with the author's permission.",
  project: "Principia parts (units of work: id, title, track, status, links), memos and Lean files of this workspace's public repo.",
};

function checkboxes() {
  const box = document.getElementById("classes");
  const byKey = Object.fromEntries(boot.classes.map((c) => [c.key, c]));
  for (const [label, keys] of GROUPS) {
    const g = el("div", { class: "group", role: "group", "aria-label": label }, el("span", { class: "glabel" }, label));
    for (const key of keys) {
      const c = byKey[key];
      if (!c) continue;
      const cb = el("input", { type: "checkbox", value: key, onchange: () => {
        const on = new Set(state.c);
        cb.checked ? on.add(key) : on.delete(key);
        go({ c: boot.classes.map((x) => x.key).filter((k) => on.has(k)) }, { replace: false });
      } });
      const tip = `tip-${key}`;
      g.append(el("span", { class: "cat" },
        el("label", {}, cb, ` ${c.label} `, el("span", { class: "n", "data-key": key }, fmtN(c.n))),
        el("button", { type: "button", class: "info", "aria-label": `What is in ${c.label}?`, "aria-describedby": tip,
          onclick: (e) => e.currentTarget.parentElement.classList.toggle("open") }, "i"),
        el("span", { role: "tooltip", id: tip, class: "tip" }, INFO[key] || "")));
    }
    box.append(g);
  }
}
function syncControls() {
  input.value = state.q;
  for (const cb of document.querySelectorAll("#classes input")) cb.checked = state.c.includes(cb.value);
  for (const n of document.querySelectorAll("#classes .n")) {
    const c = boot.classes.find((x) => x.key === n.dataset.key);
    n.textContent = fmtN(c.n);
    n.classList.remove("hits");
  }
  for (const a of document.querySelectorAll("nav a[data-view]")) a.classList.toggle("here", a.dataset.view === (state.v || (state.q || state.r ? "search" : "")));
  document.getElementById("sqlbtn").setAttribute("aria-pressed", String(state.adv));
  document.getElementById("adv").hidden = !state.adv;
}
function showCounts(got) {
  for (const n of document.querySelectorAll("#classes .n")) {
    const c = boot.classes.find((x) => x.key === n.dataset.key);
    const hits = got[c.key] || 0;
    n.replaceChildren(el("b", {}, fmtN(hits)), ` of ${fmtN(c.n)}`);
    n.classList.add("hits");
    n.title = `${fmtN(hits)} matching records of ${fmtN(c.n)} in this category`;
  }
}

// ---------------------------------------------------------------------- home
const EXAMPLES = [
  ["Terras stopping time", "Every word must match, stemmed: stopping, stops, stopped."],
  ["author:Lagarias survey", "Look in one column: author:, title: or text:."],
  ["title:cycl* 3x+1 lower bound", "A prefix in one column: cycle, cycles, cyclic in titles; the other words anywhere."],
  ["Krasikov OR Lagarias density", "Either name, and density."],
  ["5x+1", "Maps are folded, so 5x+1, 5n+1 and 5 x + 1 find the same records."],
  ["Lean year:2026.. kind:preprint", "Filters: a year range and a kind, with words or without."],
  ["ergodic source:fringe", "One source: the citation neighbourhood of the corpus."],
  ["collatz -lean", "Leave words out with a minus. Here among the formal conjectures.", ["conjectures"]],
  ["10.4064/aa-30-3-241-252", "A DOI, arXiv id, note id, Stacks tag or Lean name opens the record directly."],
];

function syntax(q) {
  const out = [];
  for (const m of q.matchAll(/(\s+)|(-?)([A-Za-z]+:)?("[^"]*"|\S+)/g)) {
    if (m[1]) { out.push(m[1]); continue; }
    if (m[2]) out.push(el("span", { class: "x-op" }, "-"));
    if (m[3]) out.push(el("span", { class: "x-field" }, m[3]));
    const t = m[4];
    if (t === "OR" || t === "NOT" || t === "AND") out.push(el("span", { class: "x-op" }, t));
    else if (t.startsWith('"')) out.push(el("span", { class: "x-phrase" }, t));
    else if (t.endsWith("*")) out.push(t.slice(0, -1), el("span", { class: "x-op" }, "*"));
    else out.push(t);
  }
  return el("code", { class: "q" }, out);
}

function home() {
  current++;
  show(
    el("section", { class: "intro" },
      el("p", {}, `Search ${fmtN(boot.records)} papers, notes, Lean declarations and conjectures around the 3x+1 problem. `,
        "The whole index runs in your browser from one database file; there is no server. ",
        navLink({ v: "about", r: "", q: "" }, "About the data"), ".")),
    el("section", { class: "examples" },
      el("h2", {}, "Try these queries"),
      el("ul", {}, EXAMPLES.map(([q, why, cats]) => el("li", {},
        navLink({ q, r: "", v: "", c: cats || [...defaults] }, syntax(q), "ex"),
        el("span", { class: "why" }, why))))));
  done();
}

// ---------------------------------------------------------------------- search
async function doSearch(offset = 0) {
  const mine = ++current;
  const { q, any, text } = state;
  if (!offset) show(el("p", { class: "quiet" }, "Searching\u2026"));
  await ready;
  const res = await call("search", { q, chosen: state.c, offset, text, any });
  if (mine !== current) return;
  const words = highlightWords(q);
  lastSql = res.sql || "";
  fillSql();
  const more = res.more ? el("button", { class: "more", onclick: () => doSearch(offset + 20) }, "Show 20 more") : null;
  const nodes = [
    res.relaxed ? el("p", { class: "quiet" }, "No record has every word; showing records with any of them.") : null,
    res.exact.length ? el("h2", {}, "Exact id") : null,
    res.exact.map((c) => card(c, { note: "exact id", words })),
    res.hits.map((c) => card(c, { words })),
    !res.exact.length && !res.hits.length && !offset
      ? el("p", { class: "quiet" }, "Nothing found in the ticked categories. Try fewer words, or tick a category whose count above is not zero.") : null,
    more,
    res.idOnly ? el("button", { class: "more", onclick: () => go({ text: true }) }, "Also search the text for this") : null,
    res.few ? el("button", { class: "more", onclick: () => go({ any: true }) }, "Show records with any of the words") : null,
  ];
  if (offset) { main.querySelector("button.more")?.remove(); main.append(...nodes.flat().filter(Boolean)); }
  else show(nodes);
  done();
  if (!offset && !res.idOnly) call("counts", { q, any: any || res.relaxed }).then((got) => mine === current && showCounts(got), () => {});
  enrich([...res.exact, ...res.hits], words, mine).catch(() => {});
}

// ---------------------------------------------------------------------- record
const REL = {
  out: { mentions: "Mentions", cites: "Cites", refs: "Refers to", same_as: "Same work", formalized_by: "Formalized by",
    formalizes: "Formalizes", member_of: "Member of", part_of: "Part of", bears_on: "Bears on", bridges: "Bridges" },
  in: { mentions: "Mentioned by", cites: "Cited by", refs: "Referred to by", same_as: "Same work", formalized_by: "Formalizes",
    formalizes: "Formalized by", member_of: "Has members", part_of: "Has parts", bears_on: "Borne on by", bridges: "Bridged by" },
};
const PER = 8;

function row(c, extra) {
  const a = el("a", { href: "#", class: "rtitle", onclick: async (e) => {
    e.preventDefault();
    go(recordPatch(await call("cidOf", { rid: c.rid })));
  } }, rich(c.title || "(untitled)", { inline: true }));
  return el("li", { class: "row" }, el("div", { class: "rhead" }, kindChip(c), a), el("div", { class: "rmeta" },
    [c.who, c.date ? when(c.date) : null].filter(Boolean).join(", "), extra));
}

function capped(list, render, more) {
  const ul = el("ul", { class: "rows" }, list.slice(0, PER).map(render));
  const rest = list.slice(PER);
  const btn = rest.length || more ? el("button", { class: "more small", onclick: async () => {
    btn.remove();
    ul.append(...rest.map(render));
    if (more) { const got = await more(); ul.append(...got.map(render)); }
  } }, "Show more") : null;
  return [ul, btn];
}

function relatedWhy(r) {
  const how = r.via > 1 ? `cited or mentioned together by ${r.via} records` : "cited or mentioned together by one record";
  const ex = r.ex ? [", e.g. ", el("span", { class: "ex" }, r.ex.title || "")] : [];
  const pct = Math.max(4, Math.round((r.w / (r.top || r.w || 1)) * 100));
  return el("span", { class: "why" },
    el("span", { class: "meter", title: `weight ${r.w}: the sum over shared citers of 1/ln(1 + their number of links)` },
      el("span", { style: null, "data-w": pct })), ` ${how}`, ...ex);
}

function tabs(groups, rid) {
  if (!groups.length) return null;
  const bar = el("div", { class: "tabbar", role: "tablist" });
  const panes = el("div", {});
  groups.forEach((g, i) => {
    const id = `tab-${i}`;
    const b = el("button", { role: "tab", id: `${id}-b`, "aria-controls": id, "aria-selected": String(i === 0), type: "button",
      onclick: () => {
        for (const x of bar.children) x.setAttribute("aria-selected", String(x === b));
        for (const p of panes.children) p.hidden = p.id !== id;
      } }, `${g.label} (${fmtN(g.total)})`);
    bar.append(b);
    const more = g.total > g.cards.length ? (() => {
      let offset = g.cards.length;
      return async () => { const got = await call("edges", { rid, dir: g.dir, rel: g.rel, offset, limit: 50 }); offset += got.length; return got; };
    })() : null;
    panes.append(el("div", { role: "tabpanel", id, "aria-labelledby": `${id}-b`, hidden: i !== 0 }, capped(g.cards, (c) => row(c), more)));
  });
  return [bar, panes];
}

function idLinks(ids) {
  const base = { doi: "https://doi.org/", arxiv: "https://arxiv.org/abs/", openalex: "https://openalex.org/", zenodo: "https://zenodo.org/records/" };
  return Object.entries(ids).flatMap(([s, vs]) => vs.map((v) => (base[s] ? external(base[s] + encodeURI(v), `${s}:${v}`) : el("span", {}, `${s}:${v}`))));
}

function allFields(c, d) {
  const rowsOf = [];
  const add = (k, v) => { if (v !== null && v !== undefined && v !== "" && !(typeof v === "object" && !Object.keys(v).length)) rowsOf.push([k, v]); };
  for (const k of ["cid", "source", "kind", "subkind", "trust", "status", "date", "url", "who", "flags", "pr"]) add(k, k === "cid" ? d.cid : c[k]);
  for (const [k, v] of Object.entries(json(d.fields, {}))) add(k, v);
  for (const [k, v] of Object.entries(json(d.extra, {}))) add(`extra.${k}`, v);
  for (const [k, v] of Object.entries(json(d.signals, {}))) add(`signals.${k}`, v);
  add("tags", json(d.tags, []));
  add("ids", json(d.ids, {}));
  add("index built", when(meta.built_at));
  return el("details", { class: "fields" }, el("summary", {}, "All fields"),
    el("table", {}, el("tbody", {}, rowsOf.map(([k, v]) => el("tr", {}, el("th", { scope: "row" }, k),
      el("td", {}, typeof v === "object" ? JSON.stringify(v) : safeUrl(String(v)) ? external(String(v), String(v)) : String(v)))))),
    el("p", { class: "quiet" }, "Dates are as the source gives them (often a year or a day). The index build time is when this snapshot was made."));
}

async function doRecord() {
  const mine = ++current;
  show(el("p", { class: "quiet" }, "Loading record\u2026"));
  await ready;
  const r = await call("record", { cid: state.r });
  if (mine !== current) return;
  if (!r) return show(el("p", {}, "No record with that id. It may have left the index since the link was made; try a search."));
  const d = r.detail, c = r.card;
  const words = highlightWords(state.q);
  const authors = json(d.authors, []);
  const isNote = c.source === "notes";
  const groups = [];
  for (const [dir, list] of [["in", r.in], ["out", r.out]]) {
    for (const g of list) groups.push({ ...g, dir, label: REL[dir][g.rel] || `${g.rel} (${dir})` });
  }
  groups.sort((a, b) => (b.rel === "mentions" && b.dir === "in") - (a.rel === "mentions" && a.dir === "in") || b.total - a.total);
  const venue = json(d.extra, {}).venue;
  const extra = json(d.extra, {});
  const primary = safeUrl(c.url)
    ? external(c.url, isNote ? "Read the full note on Principia \u2192" : `Open ${linkLabel(c.url)}`, "primary") : null;
  const ext = json(d.external, []);
  show(
    el("div", { class: "recgrid" },
      el("article", { class: "record" },
        chips(c),
        el("h2", {}, rich(c.title || "(untitled)", { inline: true })),
        authors.length ? el("div", { class: "who" }, authors.join(", ")) : null,
        venue ? el("div", { class: "quiet" }, venue) : null,
        c.flags ? el("div", { class: "flag" }, c.flags) : null,
        d.body ? el("div", { class: `body${isNote ? " lead" : ""}` }, rich(d.body, { words })) : el("p", { class: "quiet" },
          safeUrl(c.url) ? "No text is included for this record; its source has it." : "No text is included for this record."),
        isNote ? el("p", { class: "quiet small" }, "Farmhand shows only the first sentences of a note; the note itself lives on Principia.") : null,
        extra.module ? el("p", { class: "quiet" }, `${extra.repo ? `${extra.repo}: ` : ""}${extra.module}${extra.line ? `, line ${extra.line}` : ""}`) : null,
        el("div", { class: "out" }, primary, ...idLinks(json(d.ids, {}))),
        allFields(c, d),
        ext.length ? el("details", { class: "fields" }, el("summary", {}, `Links outside the index (${ext.length})`),
          el("ul", {}, ext.map(([rel, t]) => el("li", {}, `${REL.out[rel] || rel}: ${t}`)))) : null),
      el("aside", { class: "links" },
        el("section", { class: "pane" }, el("h3", {}, "Links"), groups.length ? tabs(groups, c.rid) : el("p", { class: "quiet" }, "No links to other records.")),
        el("section", { class: "pane" }, el("h3", {}, `Related (${r.related.length})`),
          el("p", { class: "quiet small" }, "Records cited or mentioned by the same records as this one, strongest first."),
          r.related.length ? capped(r.related.map((x) => ({ ...x, top: r.related[0].w })), (x) => row(x, relatedWhy(x)))
            : el("p", { class: "quiet" }, "None found.")))));
  for (const m of main.querySelectorAll(".meter > span")) m.style.width = `${m.dataset.w}%`;
  done();
}

// ---------------------------------------------------------------------- almanac
async function doAlmanac(offset = 0, list = null) {
  const mine = ++current;
  if (!offset) {
    show(el("section", { class: "almanac" },
      el("h2", {}, "The Farmhand's Almanac"),
      el("p", {}, "Everything dated in the index, newest first: papers, project notes, parts and repo files together. ",
        "To follow new papers and notes in a feed reader, subscribe to the ",
        external(FEED, "Atom feed"), ", which lists each new find once."),
      list = el("div", { class: "days" }, el("p", { class: "quiet" }, "Loading\u2026"))));
  }
  await ready;
  const until = `${(meta.built_at || boot.built_at || "9999").slice(0, 10)}~`;
  const got = await call("almanac", { until, offset, limit: 50 });
  if (mine !== current) return;
  if (!offset) list.replaceChildren();
  let day = list.lastElementChild?.dataset.day, ul = list.lastElementChild?.querySelector("ul");
  for (const c of got) {
    const d = c.date.slice(0, 10);
    if (d !== day) {
      day = d;
      ul = el("ul", { class: "rows" });
      list.append(el("section", { class: "day", "data-day": d }, el("h3", {}, when(d)), ul));
    }
    ul.append(row(c, c.source !== "notes" ? el("span", {}, " ", statusChips(c)) : null));
  }
  main.querySelector("button.older")?.remove();
  if (got.length === 50) main.querySelector(".almanac").append(el("button", { class: "more older", onclick: () => doAlmanac(offset + 50, list) }, "Older"));
  done();
}

// ---------------------------------------------------------------------- about
function releaseOf() {
  return meta.release || (meta.version ? `index-${meta.version.split(".").slice(1).join(".")}` : "");
}
function buildFacts() {
  const rel = releaseOf();
  const counts = json(meta.class_counts, null) || Object.fromEntries(boot.classes.map((c) => [c.key, c.n]));
  return el("table", { class: "facts" }, el("tbody", {},
    el("tr", {}, el("th", { scope: "row" }, "Version"), el("td", {}, meta.version || boot.version || "?", " ",
      rel ? external(`${REPO}/releases/tag/${rel}`, `GitHub release ${rel}`) : null, " ",
      meta.version ? external(`${HF}/tree/${encodeURIComponent(meta.version)}`, "Hugging Face files at this version") : null)),
    el("tr", {}, el("th", { scope: "row" }, "Snapshot built"), el("td", {}, when(meta.built_at || boot.built_at))),
    meta.git_commit ? el("tr", {}, el("th", { scope: "row" }, "Code commit"), el("td", {}, external(`${REPO}/commit/${meta.git_commit}`, meta.git_short || meta.git_commit.slice(0, 10)))) : null,
    meta.builder ? el("tr", {}, el("th", { scope: "row" }, "Built by"), el("td", {}, meta.builder)) : null,
    el("tr", {}, el("th", { scope: "row" }, "Records"), el("td", {}, fmtN(meta.records || boot.records), ": ",
      boot.classes.map((c) => `${c.label} ${fmtN(counts[c.key] ?? c.n)}`).join(", "))),
    meta.snapshot_sha256 ? el("tr", {}, el("th", { scope: "row" }, "Snapshot sha256"), el("td", { class: "mono" }, meta.snapshot_sha256)) : null));
}

function about() {
  current++;
  show(el("section", { class: "about" },
    el("h2", {}, "About Farmhand"),
    el("p", {}, "Farmhand is a search page for the literature around the Collatz (3x+1) problem and for the work of the ",
      external(PROJECT, "Principia Collatz project"), ". It searches papers, preprints and books with their abstracts, the project's research notes, ",
      "Lean declarations, formal conjectures and the project's approach atlas, and follows the citations and mentions between them."),
    el("p", {}, "It has no server. The page opens one SQLite file with SQLite compiled to WebAssembly and reads only the parts a search needs, ",
      "over HTTP range requests. The footer shows what each step downloaded."),
    el("h3", {}, "What is included"),
    el("p", {}, "Titles, authors, dates, identifiers, links, abstracts where their licence allows, the citation and mention graph with PageRank, ",
      "and project notes as metadata with a one- or two-sentence lead. Full texts, PDFs and note bodies are not included; every record links to its source."),
    el("h3", {}, "Data and code"),
    el("ul", {},
      el("li", {}, external(HF, "Hugging Face dataset"), ": this database (unified_public.sqlite) and the same records as JSON lines and Parquet."),
      el("li", {}, external(`${REPO}/releases/tag/index-latest`, "GitHub release index-latest"), ": the snapshot (unified_public.jsonl.gz) and its manifest."),
      el("li", {}, external(REPO, "Public repository"), ": the code that builds the index and this page."),
      el("li", {}, external(FEED, "The Farmhand's Almanac feed"), " (Atom): new papers and notes as they arrive."),
      el("li", {}, el("a", { href: "llms.txt" }, "llms.txt"), ": for agents and scripts. The schema, the search syntax and example SQL; query the file directly instead of scraping this page.")),
    el("h3", {}, "This build"),
    buildFacts(),
    el("h3", {}, "The name"),
    el("p", {}, "The name Collatz is said to come from the Upper Sorbian ", el("i", { lang: "hsb" }, "h\u00f3lc"), ": boy, apprentice, farmhand.")));
  done();
}

// ---------------------------------------------------------------------- advanced mode
const sqlBox = document.getElementById("sql");
function fillSql() {
  if (!state.adv) return;
  if (state.sql) { if (sqlBox.value !== state.sql) sqlBox.value = state.sql; return; }
  sqlBox.value = lastSql
    ? `${lastSql}\n-- then the page reads the rows: SELECT ${"rid, title, who, date, url, snip"} FROM card WHERE rid IN (...)`
    : "SELECT k, v FROM meta";
}
async function runSql() {
  const out = document.getElementById("sqlout");
  const text = sqlBox.value.trim();
  if (!text) return;
  if (text !== state.sql) { state = { ...state, sql: text }; history.replaceState(null, "", location.pathname + writeState(state, defaults)); }
  out.replaceChildren(el("p", { class: "quiet" }, "Running\u2026"));
  await ready;
  try {
    const res = await call("sql", { sql: text });
    const ridCol = res.columns.indexOf("rid");
    out.replaceChildren(
      el("p", { class: "quiet" }, `${res.rows.length}${res.truncated ? "+" : ""} rows in ${Math.round(res.ms)} ms${res.truncated ? " (shown up to 200; add a LIMIT)" : ""}.`),
      el("div", { class: "scroll" }, el("table", { class: "grid" },
        el("thead", {}, el("tr", {}, res.columns.map((c) => el("th", { scope: "col" }, c)))),
        el("tbody", {}, res.rows.map((r) => el("tr", {}, r.map((v, i) => el("td", {}, i === ridCol && Number.isInteger(v)
          ? el("a", { href: "#", onclick: async (e) => { e.preventDefault(); go(recordPatch(await call("cidOf", { rid: v }))); } }, String(v))
          : v === null ? el("span", { class: "quiet" }, "NULL") : String(v).slice(0, 300)))))))));
  } catch (e) {
    out.replaceChildren(el("p", { class: "error" }, e.message));
  }
  done();
}

// ---------------------------------------------------------------------- routing
function route() {
  syncControls();
  delete document.body.dataset.done;
  let p;
  if (state.r) p = doRecord();
  else if (state.v === "almanac") p = doAlmanac();
  else if (state.v === "about") return about();
  else if (state.q.trim()) p = doSearch();
  else { home(); p = null; }
  if (state.adv) { fillSql(); if (state.sql && !state.q && !state.r) runSql(); }
  p?.catch((e) => show(el("p", { class: "error" }, `Could not read the index: ${e.message}`)));
}

/** Old links: #r=<cid> and #new. */
function upgradeHash() {
  const h = location.hash.slice(1);
  if (h.startsWith("r=")) state.r = decodeURIComponent(h.slice(2));
  else if (h === "new") state.v = "almanac";
  else return;
  history.replaceState(null, "", location.pathname + writeState(state, defaults));
}

function footer() {
  const rel = releaseOf();
  const f = document.getElementById("build");
  f.replaceChildren("Index ",
    rel ? external(`${REPO}/releases/tag/${rel}`, meta.version || rel) : meta.version || "",
    ", built ", when(meta.built_at || boot.built_at),
    ...(meta.git_commit ? [", code ", external(`${REPO}/commit/${meta.git_commit}`, meta.git_short || meta.git_commit.slice(0, 10))] : []),
    ". ", external(HF, "Data on Hugging Face"), ".");
}

/** The bootstrap next to the database, then the database. HF tags each upload with its version: prefer that fixed file, so a
 * nightly replacement can't change pages under an open tab; fall back to the address as given. */
async function start() {
  const first = new URLSearchParams(location.search);
  const dbUrl = new URL(first.get("db") || DB_URL, location.href);
  const bootUrl = new URL("bootstrap.json", dbUrl);
  const load = async () => {
    const r = await fetch(bootUrl, { cache: "no-cache" });
    if (!r.ok) throw new Error(`bootstrap.json: HTTP ${r.status}`);
    return r.json();
  };
  boot = await load();
  defaults = boot.classes.filter((c) => c.default).map((c) => c.key);
  meta = { version: boot.version, built_at: boot.built_at, release: boot.release, git_commit: boot.git_commit,
    git_short: (boot.git_commit || "").slice(0, 10), builder: boot.builder, records: boot.records };
  state = readState(location.search, defaults);
  upgradeHash();
  checkboxes();
  footer();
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
  ready.then((info) => {
    meta = { ...meta, ...(info?.meta || {}) };
    footer();
    document.getElementById("status").textContent = "Index ready. ";
  }, (e) => show(el("p", { class: "error" }, `Could not open the database: ${e.message}`)));
  route();
}

// ---------------------------------------------------------------------- controls
document.getElementById("form").addEventListener("submit", (e) => {
  e.preventDefault();
  go({ q: input.value.trim(), r: "", v: "", any: false, text: false, sql: "" });
});
document.getElementById("sqlbtn").addEventListener("click", () => go({ adv: !state.adv }, { replace: true }));
document.getElementById("sqlrun").addEventListener("click", runSql);
document.getElementById("sqlreset").addEventListener("click", () => {
  state = { ...state, sql: "" };
  history.replaceState(null, "", location.pathname + writeState(state, defaults));
  fillSql();
});
sqlBox.addEventListener("keydown", (e) => { if (e.key === "Enter" && (e.metaKey || e.ctrlKey)) runSql(); });
for (const a of document.querySelectorAll("nav a[data-view]")) {
  a.addEventListener("click", (e) => {
    if (e.metaKey || e.ctrlKey) return;
    e.preventDefault();
    const v = a.dataset.view;
    go(v === "search" ? { v: "", r: "" } : { v: v === "home" ? "" : v, r: "", q: v === "home" ? "" : state.q });
  });
}
addEventListener("popstate", () => { state = readState(location.search, defaults); route(); });
start().catch((e) => show(el("p", { class: "error" }, `Could not load the index: ${e.message}`)));
