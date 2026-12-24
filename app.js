// The page: state (all of it in the query string), routing and rendering. Record text goes in as text nodes or through
// md.js (DOM only); only http(s) URLs become links.
import { DB_URL, RECORD_URL_STYLE } from "./config.js";
import { authorQuery, highlightWords, locate, pageOf, readState, relatedReasons, upgradeLegacy, writeState } from "./query.js";
import { render as rich, wordsRegex } from "./md.js";

const FEED = "https://raw.githubusercontent.com/makmanalp/principia-coordinator/main/work/feed/atom.xml";
const PROJECT = "https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5";
const HF = "https://huggingface.co/datasets/principia-math/collatz-knowledge-graph";
const REPO = "https://github.com/makmanalp/principia-coordinator";
const KG = "https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3"; // the project's knowledge graph (principia/index_release.KG_URL)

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
let toTop = false;
/** Swap the page in one step. The old page stays (dimmed by .busy) while the next loads: wiping it to a one-line
 * "Loading" first collapsed the page, so the scrollbar and footer jumped on every click. */
const show = (...nodes) => {
  main.replaceChildren(...nodes.flat(Infinity).filter(Boolean));
  clearTimeout(busyTimer);
  main.classList.remove("busy");
  main.removeAttribute("aria-busy");
  if (restoreY !== null) { scrollTo({ top: restoreY }); restoreY = null; toTop = false; }
  else if (toTop) { toTop = false; if (scrollY > 0) scrollTo({ top: 0 }); }
};
let restoreY = null; // Back/Forward: where that page was scrolled to (history.state.y), applied once it is drawn
/** The next page is on its way: dim the current one after a short delay (fast answers never flash). */
let busyTimer = 0;
function busy() {
  main.setAttribute("aria-busy", "true");
  clearTimeout(busyTimer);
  busyTimer = setTimeout(() => main.getAttribute("aria-busy") && main.classList.add("busy"), 150);
}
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
// The site root: every page is a copy of this shell whose <base> points there (tools/farmhand_pages.py). Pinned as an
// absolute URL at start, so relative links keep resolving from the root after pushState moves to another page.
const baseEl = document.querySelector("base");
const ROOT = new URL(baseEl?.getAttribute("href") || "./", location.href);
if (baseEl) baseEl.href = ROOT.href;
const urlOf = (s) => new URL(writeState(s, defaults, RECORD_URL_STYLE), ROOT).href;
const here = () => {
  const { page, id } = locate(location.href.slice(ROOT.href.length));
  return readState(page, location.search, defaults, id);
};
function go(patch, { replace = false } = {}) {
  const page = (s) => `${s.r}|${s.v}|${s.q}`;
  const before = page(state);
  state = { ...state, ...patch };
  toTop = page(state) !== before;
  history.replaceState({ y: scrollY }, "");
  const url = urlOf(state);
  (replace ? history.replaceState : history.pushState).call(history, null, "", url);
  route();
}
const href = (patch) => urlOf({ ...state, any: false, text: false, ...patch });
function navLink(patch, label, cls) {
  return el("a", { href: href(patch), class: cls, onclick: (e) => {
    if (e.metaKey || e.ctrlKey || e.shiftKey || e.button) return;
    e.preventDefault();
    go({ any: false, text: false, ...patch });
  } }, label);
}
const recordPatch = (cid) => ({ r: cid, v: "" });
/** One author's name as a search for it, in every category (a shareable link: c lists them all). */
const authorLink = (name) => navLink({ q: authorQuery(name), r: "", v: "", c: boot.classes.map((x) => x.key) }, name, "author");
/** "A, B, C et al." with each name a link. */
function whoLinks(who) {
  const s = String(who || "");
  const etal = /\s+et al\.?$/.test(s);
  const names = s.replace(/\s+et al\.?$/, "").split(/\s*,\s*/).filter(Boolean);
  const out = [];
  names.forEach((n, i) => out.push(i ? ", " : "", authorLink(n)));
  if (etal) out.push(" et al.");
  return out;
}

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
  // the source link sits beside the title, small; enrich() adds the record's other ids (DOI, arXiv, OpenAlex) there
  const tids = el("span", { class: "tids" }, safeUrl(c.url) ? external(c.url, linkLabel(c.url)) : null);
  return el("article", { class: "card", "data-rid": c.rid },
    chips(c),
    note ? el("span", { class: "tag" }, note) : null,
    el("div", { class: "tline" }, title, tids),
    c.who ? el("div", { class: "who" }, whoLinks(c.who)) : null,
    snip);
}

/** Small muted numbers for a hit; each one only when the database has it. */
function numbers(g) {
  const out = [];
  if (g.cited) out.push(el("span", { title: `Cited by ${fmtN(g.cited)} works (OpenAlex count)` }, `cited ${fmtN(g.cited)}`));
  if (g.mentions) out.push(el("span", { title: `Mentioned by ${fmtN(g.mentions)} records in the index (project notes, parts, memos)` }, `${fmtN(g.mentions)} ${g.mentions === 1 ? "mention" : "mentions"}`));
  if (g.related) out.push(el("span", { title: `${g.related} related records (cited or mentioned together with this one)` }, `${g.related} related`));
  return out.length ? el("span", { class: "nums" }, out) : null;
}
/** The record's DOI, arXiv and OpenAlex ids as links (from the build's id table), leaving out the one already shown. */
function idAnchors(ids, except) {
  const base = boot.id_urls || {};
  return ["doi", "arxiv", "openalex"].flatMap((s) => (ids[s] || []).slice(0, 1).map((v) => {
    const u = base[s] ? base[s] + encodeURI(v) : null;
    return u && u !== except ? external(u, linkLabel(u)) : null;
  })).filter(Boolean);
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
    const g = got[c.rid] || {};
    if (g.cid) {
      const a = node.querySelector("a.title");
      a.dataset.cid = g.cid;
      a.href = href(recordPatch(g.cid));
    }
    node.querySelector(".tids")?.append(...idAnchors(json(g.ids, {}), c.url));
    const nums = numbers(g);
    const date = node.querySelector(".chips .date");
    if (nums) date ? date.before(nums) : node.querySelector(".chips").append(nums);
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
  document.body.classList.toggle("mini", Boolean(state.r || state.v));
  document.getElementById("classes").inert = Boolean(state.r || state.v);
  for (const cb of document.querySelectorAll("#classes input")) cb.checked = state.c.includes(cb.value);
  // a new search keeps the last counts (dimmed) until its own arrive: resetting them first made the row jump twice
  if (state.q.trim() && !state.r && !state.v) { document.getElementById("classes").classList.add("stale"); }
  else for (const n of document.querySelectorAll("#classes .n")) {
    const c = boot.classes.find((x) => x.key === n.dataset.key);
    n.textContent = fmtN(c.n);
    n.classList.remove("hits");
  }
  for (const a of document.querySelectorAll("nav a[data-view]")) a.classList.toggle("here", a.dataset.view === (state.v || (state.q || state.r ? "search" : "")));
  document.getElementById("sqlbtn").setAttribute("aria-pressed", String(state.adv));
  document.getElementById("adv").hidden = !state.adv;
}
function showCounts(got) {
  document.getElementById("classes").classList.remove("stale");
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
  if (!offset) busy();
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
    c.who ? whoLinks(c.who) : null, c.who && c.date ? ", " : null, c.date ? when(c.date) : null, extra));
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

/** Why a related record is here: a strength meter and short reason chips; the full sentence (with an example of a record
 * citing both) is the tooltip. */
function relatedWhy(r, authors) {
  const { chips: why, tip } = relatedReasons(r, authors);
  const pct = Math.max(4, Math.round((r.w / (r.top || r.w || 1)) * 100));
  return el("span", { class: "why", title: tip, tabindex: "0", "aria-label": tip },
    el("span", { class: "meter", "aria-hidden": "true" }, el("span", { "data-w": pct })),
    why.map((c) => el("span", { class: `rchip r-${/^(in|out)-/.test(c.code) ? "link" : c.code}` }, c.label)));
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

/** The record in the project's knowledge graph, which holds the project notes (#node-<id>, its plain-hash encoding:
 * "-" is written "-h"). Other kinds have no node there that follows from the record alone. */
function networkLink(c, d) {
  const m = c.source === "notes" && String(d.cid || "").match(/(n-[0-9a-f]{6,})$/);
  return m ? external(`${KG}#node-${m[1].replace(/-/g, "-h")}`, "Network view") : null;
}

function idLinks(ids) {
  const base = boot.id_urls || {};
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
  busy();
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
        authors.length ? el("div", { class: "who" }, authors.map((a, i) => [i ? ", " : "", authorLink(a)])) : null,
        venue ? el("div", { class: "quiet" }, venue) : null,
        c.flags ? el("div", { class: "flag" }, c.flags) : null,
        d.body ? el("div", { class: `body${isNote ? " lead" : ""}` }, rich(d.body, { words })) : el("p", { class: "quiet" },
          safeUrl(c.url) ? "No text is included for this record; its source has it." : "No text is included for this record."),
        isNote ? el("p", { class: "quiet small" }, "Farmhand shows only the first sentences of a note; the note itself lives on Principia.") : null,
        extra.module ? el("p", { class: "quiet" }, `${extra.repo ? `${extra.repo}: ` : ""}${extra.module}${extra.line ? `, line ${extra.line}` : ""}`) : null,
        el("div", { class: "out" }, primary, ...idLinks(json(d.ids, {})), networkLink(c, d)),
        allFields(c, d),
        ext.length ? el("details", { class: "fields" }, el("summary", {}, `Links outside the index (${ext.length})`),
          el("ul", {}, ext.map(([rel, t, u]) => el("li", {}, `${REL.out[rel] || rel}: `, external(u, t) || t)))) : null),
      el("aside", { class: "links" },
        el("section", { class: "pane" }, el("h3", {}, "Links"), groups.length ? tabs(groups, c.rid) : el("p", { class: "quiet" }, "No links to other records.")),
        el("section", { class: "pane" }, el("h3", {}, `Related (${r.related.length})`),
          el("p", { class: "quiet small" }, "Records cited or mentioned by the same records as this one, strongest first. Hover a reason for the details."),
          r.related.length ? capped(r.related.map((x) => ({ ...x, top: r.related[0].w })), (x) => row(x, relatedWhy(x, authors)))
            : el("p", { class: "quiet" }, "None found.")))));
  for (const m of main.querySelectorAll(".meter > span")) m.style.width = `${m.dataset.w}%`;
  done();
}

// ---------------------------------------------------------------------- almanac
/** The Almanac's categories: ?al=..., else papers only. The Almanac is about new papers (user, 24 Dec);
 * notes, parts, statements and Lean declarations would swamp it and are one click away. */
const ALMANAC_DEFAULT = ["papers"];
const almanacOn = () => state.al ?? ALMANAC_DEFAULT.filter((k) => boot.classes.some((c) => c.key === k));

const RULE = "Shown by default: papers that name a Collatz-type term, cite or are cited by one that does, or are cited in a project note.";
/** web_schema 3 databases carry the listing day and the relevance floor; older ones are listed by date, unfiltered. */
const dated = () => Number(boot.web_schema) >= 3;

function almanacFilters() {
  const on = new Set(almanacOn());
  return el("div", { class: "afilters", role: "group", "aria-label": "Show in the Almanac" },
    boot.classes.map((c) => el("button", { type: "button", class: "achip", "aria-pressed": String(on.has(c.key)),
      onclick: () => {
        on.has(c.key) ? on.delete(c.key) : on.add(c.key);
        const next = boot.classes.map((x) => x.key).filter((k) => on.has(k));
        const dflt = boot.classes.map((x) => x.key).filter((k) => ALMANAC_DEFAULT.includes(k));
        go({ al: next.join() === dflt.join() ? null : next }, { replace: true });
      } }, c.label)),
    dated() ? el("button", { type: "button", class: "achip aevery", "aria-pressed": String(!!state.every), title: RULE,
      onclick: () => go({ every: !state.every }, { replace: true }) }, "Show everything") : null);
}

/** Notes of the last week (or month) that the most records cite or mention; computed at build time (bootstrap). */
function topNotes() {
  const t = boot.top_notes;
  if (!t?.cards?.length) return null;
  const span = t.days === 7 ? "this week" : `in the last ${t.days} days`;
  // A small, muted side box: the Almanac is about new papers; notes stay secondary (user, 24 Dec).
  return el("aside", { class: "topnotes", "aria-label": "Most-cited project notes" },
    el("h3", {}, `Most-cited notes ${span}`),
    el("ol", { class: "tn" }, t.cards.slice(0, 5).map((c) => el("li", {},
      el("a", { href: "#", title: `Cited or mentioned by ${fmtN(c.hits)} records from ${fmtN(c.people)} authors`,
        onclick: async (e) => { e.preventDefault(); go(recordPatch(await call("cidOf", { rid: c.rid }))); } },
        rich(c.title || "(untitled)", { inline: true })),
      el("span", { class: "quiet" }, ` \u00b7 ${fmtN(c.people)} people`)))),
    el("p", { class: "quiet small" }, "All notes: switch on Project notes above."));
}

async function doAlmanac(offset = 0, list = null) {
  const mine = ++current;
  const chosen = almanacOn();
  const onPage = !offset && main.querySelector(".almanac");
  if (onPage) { // a filter changed: keep the page, swap the list when it arrives
    busy();
    const on = new Set(chosen); // update the chips in place, so the pressed one keeps keyboard focus
    onPage.querySelectorAll(".achip:not(.aevery)").forEach((b, i) => b.setAttribute("aria-pressed", String(on.has(boot.classes[i].key))));
    onPage.querySelector(".aevery")?.setAttribute("aria-pressed", String(!!state.every));
    list = onPage.querySelector(".days");
  } else if (!offset) {
    show(el("section", { class: "almanac" },
      el("h2", {}, "The Farmhand's Almanac"),
      el("p", {}, "New papers in the index, newest first. Notes, project parts, statements and Lean declarations are one click away below."),
      el("p", { class: "quiet small" }, dated() ? `${RULE} ` : "", "The ", external(FEED, "Atom feed"), " carries notes too and lists each new find once."),
      almanacFilters(),
      el("div", { class: "abody" },
        list = el("div", { class: "days" }, el("p", { class: "quiet" }, "Loading\u2026")),
        topNotes())));
  }
  await ready;
  const until = `${(meta.built_at || boot.built_at || "9999").slice(0, 10)}~`;
  const got = chosen.length ? await call("almanac", { until, offset, limit: 50, chosen, every: !!state.every, dated: dated() }) : [];
  if (mine !== current) return;
  if (!offset) {
    list.replaceChildren(chosen.length ? "" : el("p", { class: "quiet" }, "Every category is off."));
    clearTimeout(busyTimer);
    main.classList.remove("busy");
    main.removeAttribute("aria-busy");
  }
  let day = list.lastElementChild?.dataset.day, ul = list.lastElementChild?.querySelector("ul");
  for (const c of got) {
    const d = c.adate.slice(0, 10);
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
  if (text !== state.sql) { state = { ...state, sql: text }; history.replaceState(history.state, "", urlOf(state)); }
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

/** Old links (?q=…&c=…&r=…&v=… at the root, #r=<cid>, #new) become the new URLs; shared links keep working. */
function upgradeOld() {
  if (pageOf(location.href.slice(ROOT.href.length))) return;
  const next = upgradeLegacy(location.search, location.hash, defaults, RECORD_URL_STYLE);
  if (next) history.replaceState(null, "", new URL(next, ROOT).href);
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
  const dbUrl = new URL(first.get("db") || DB_URL, ROOT);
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
  upgradeOld();
  state = here();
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
  requestAnimationFrame(() => requestAnimationFrame(() => document.body.classList.remove("boot")));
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
  history.replaceState(history.state, "", urlOf(state));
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
history.scrollRestoration = "manual";
addEventListener("popstate", (e) => { restoreY = e.state?.y ?? 0; state = here(); route(); });
// The small header (a record, the Almanac, About): using its search box goes to the search page, query kept, and the
// header grows back to the full controls (a CSS transition on body.mini).
input.addEventListener("focus", () => { if (document.body.classList.contains("mini")) go({ r: "", v: "" }); });
start().catch((e) => show(el("p", { class: "error" }, `Could not load the index: ${e.message}`)));
