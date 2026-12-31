// The page: state (all of it in the query string), routing and rendering. Record text goes in as text nodes or through
// md.js (DOM only); only http(s) URLs become links.
import { DB_URL, MAX_WEB_SCHEMA, RECORD_URL_STYLE } from "./config.js";
import { asAuthorQuery, authorQuery, boxText, facetCount, fileOf, foldCopies, highlightWords, locate, noFacets, pageOf, readState, relatedReasons, repoOf,
  splitQuery, upgradeLegacy, writeState } from "./query.js";
import { render as rich, wordsRegex } from "./md.js";
import { PanelState, Tracker, fmtMs, isProgress, kb, lineText } from "./progress.js";
import { StatsLog, MAX_OPS, analyzeButton, entry, ftsGloss, opLine, planButton, planTree, planWarning, stageRows, summary } from "./statslog.js";
import { MAX_RANGES, SRC, analyzeBlock, counterRows, digest, keptSummary, normMap, rangeText, timingRows } from "./analyze.js";
import { CAP, buildKey } from "./pagestore.js";
import { openIndex, readSaved, schemaSkew, staleDays } from "./boot.js";
import { buildTag as tagOf, plainClick, resolveRid } from "./links.js";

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
function call(op, args, onStats) {
  return new Promise((resolve, reject) => {
    pending.set(++nextId, { resolve, reject, op, onStats, label: typeof args?.q === "string" ? args.q : typeof args?.cid === "string" ? args.cid : "" });
    waiting.begin(nextId, op, performance.now());
    ticking();
    worker.postMessage({ id: nextId, op, args });
  });
}
worker.onmessage = ({ data }) => {
  if (isProgress(data)) { waiting.update(data, performance.now()); return paint(); } // never a reply: no `id`
  const p = pending.get(data.id);
  pending.delete(data.id);
  waiting.end(data.id);
  paint();
  if (!p) return;
  if (!data.ok) return p.reject(new Error(data.error));
  total.requests += data.stats.requests;
  total.bytes += data.stats.bytes;
  if (!QUIET.has(p.op)) { // an explain / analyze is the log's own question: not an operation of the page, so it is neither summed up nor logged
    document.getElementById("net").textContent = summary(p.op, data.stats, total.bytes);
    logged(p, data);
  }
  p.onStats?.(data.stats);
  p.resolve(data.result);
};
// What the page says while it waits (progress.js decides the words; the panel sits over the top of <main>, so nothing moves).
const waiting = new Tracker();
const panel = document.getElementById("prog"), sayEl = document.getElementById("progsay"), barEl = document.getElementById("progbar");
const spoken = document.getElementById("progsr"), feedEl = document.getElementById("progfeed");
const panelState = new PanelState(); // closed with the x or Escape: stays closed until the next full page load
let tick = 0, fed = "";
function paint() {
  const v = waiting.view(performance.now());
  panel.hidden = !panelState.visible(v);
  if (!v) { if (spoken.textContent) spoken.textContent = ""; return; }
  if (spoken.textContent !== v.announce) spoken.textContent = v.announce; // stage changes only, not every counter; kept while the panel is closed
  if (panel.hidden) return;
  sayEl.textContent = v.text;
  barEl.classList.toggle("sure", v.fraction !== null);
  barEl.style.setProperty("--done", v.fraction === null ? "0" : String(v.fraction));
  const mark = `${v.id}/${v.v}`;
  if (mark !== fed) { // the feed: what the worker is doing, newest last (text nodes only: SQL is user-influenced text)
    fed = mark;
    feedEl.replaceChildren(...v.lines.map((l) => el("li", {}, el("span", { class: "prog-t" }, lineText(l)),
      l.ms === undefined ? "" : el("span", { class: "prog-ms" }, fmtMs(l.ms)))));
  }
}
function setClosed(closed) {
  if (closed) panelState.close(); else panelState.reopen();
  document.getElementById("nerdshow").hidden = !closed;
  paint();
}
document.getElementById("progx").addEventListener("click", () => setClosed(true));
panel.addEventListener("keydown", (e) => { if (panelState.key(e.key)) setClosed(true); });
document.getElementById("nerdshow").addEventListener("click", () => setClosed(false));
/** A light timer while something is pending: shows the panel after its delay and notices a stall. */
function ticking() {
  if (tick) return;
  tick = setInterval(() => { paint(); if (!waiting.active) { clearInterval(tick); tick = 0; } }, 250);
}
// ---------------------------------------------------------------------- stats for nerds (statslog.js)
const nerd = new StatsLog();
const nerdEl = document.getElementById("nerd");
let bootMs = null, lastDetail = null, saveTimer = 0;
let bootFrom = "network", bootCheck = "", newer = null; // where the description came from; how the background check went; a newer build it found
const bootNote = () => (bootFrom === "saved" ? `saved copy, checked in background${bootCheck ? ` (${bootCheck === "same" ? "unchanged" : bootCheck === "newer" ? "a newer index exists" : "check failed"})` : ""}` : "from the network");
function logged(p, data) {
  const e = entry(p.op, p.label, data.stats);
  nerd.add(e);
  lastDetail = data.stats.detail || lastDetail;
  nerd.visit.build = (boot && buildKey(boot) || "").replace(/^(sha256|bytes)-/, "").slice(0, 12);
  if (p.op === "open" && data.result?.timing) nerd.visit.stages = stageRows(bootMs, data.result.timing, data.stats.bytes, bootNote());
  if (lastDetail) nerd.visit.cache = { kept: lastDetail.kept, memPages: lastDetail.memPages, cap: CAP, pageSize: boot?.page_size || 4096, persistent: Boolean(data.result?.timing?.persistent ?? nerd.visit.cache?.persistent) };
  scheduleSave();
  if (nerdEl.open) nerdAdd(e);
}
addEventListener("pagehide", () => nerd.save());
const clock = (t) => new Date(t).toTimeString().slice(0, 8);
const dateTime = (t) => `${new Date(t).toDateString().slice(4)}, ${clock(t)}`;
const mb = (n) => `${(n / 1e6).toFixed(1)} MB`;

/** One operation of the log: a line, and under it (opened on demand) its statements and fetches with their times. */
const plans = new Map();  // statement + bound values -> plan, once per statement for this visit
const views = new WeakMap(); // log entry -> its statements' buttons, boxes and state (as last drawn)
const planKey = (o, i) => (o.x?.[i]?.[0] ? `${o.x[i][0]}\u0000${JSON.stringify(o.x[i][1])}` : "");
const QUIET = new Set(["explain", "analyze", "bytecode"]); // the log's own questions: not operations of the page, so neither summed up nor logged
const small = (cls, ...kids) => el("div", { class: cls }, ...kids);
/** The plan box: a headed, bounded block under its statement. A full SCAN is warm-coloured, a temp B-tree mild; FTS lines get a gloss. */
function planBox(box, plan, err) {
  const lines = (plan || []).map(([depth, text]) => {
    const w = planWarning(text), gloss = ftsGloss(text);
    return el("div", { class: w ? `nerd-pl nerd-${w.kind === "scan" ? "warn" : "mild"}` : "nerd-pl", style: `margin-left:${depth * 1.1}em`, title: w?.tip },
      w ? (w.kind === "scan" ? "\u26a0 " : "\u2022 ") : "", text, gloss ? el("span", { class: "nerd-gloss" }, ` \u2014 ${gloss}`) : "");
  });
  box.replaceChildren(small("nerd-cap", "Query plan ", el("span", { class: "nerd-capnote" }, "(EXPLAIN QUERY PLAN: how SQLite will find the rows; reads nothing from the network)")),
    ...lines, err ? small("nerd-pl nerd-warn", err) : "");
}
/** The analysis box: what running the statement again cost. `d` is analyze.js digest(); `only` a kept summary line of an earlier visit. */
function analysisBox(box, o, i, d, only, err) {
  const v = views.get(o)[i];
  const rerun = !analyzeBlock(o.x?.[i]?.[0], Boolean(o.x?.[i]?.[0])) && !v.st.anBusy
    ? el("button", { type: "button", class: "ghost nerd-explain", title: "Run the statement again (may download database pages)", onclick: () => analyzeOne(o, i) }, "Run again") : "";
  const head = small("nerd-cap", "Analyze (ran the query again) ", rerun);
  if (!d) { box.replaceChildren(head, only ? small("nerd-sum", only) : "", only ? small("nerd-capnote", "Summary kept from an earlier visit; the details were kept for that visit only.") : "", err ? small("nerd-pl nerd-warn", err) : ""); return; }
  const tbl = (rows) => el("table", { class: "nerd-table" }, el("tbody", {}, ...rows.map((r) => el("tr", {}, ...r.map((c, k) => el(k === 0 ? "th" : "td", k === 0 ? { scope: "row" } : {}, c))))));
  const pages = el("details", {}, el("summary", {}, `Database pages touched (${fmtN(d.total)})`),
    d.total ? el("div", {},
      tbl(d.trees.map((t) => [t.tree === "unknown" ? "unknown table or index" : t.tree, `${fmtN(t.pages)} ${t.pages === 1 ? "page" : "pages"}`, Object.entries(t.by).map(([k, n]) => `${n} ${SRC[k]}`).join(", ")])),
      d.mapped ? "" : small("nerd-capnote", "Which table or index owns each page is not known: this build of the index has no page map."),
      small("nerd-ranges", d.runs.slice(0, MAX_RANGES).map((r) => `${r.tree ? `${r.tree} ` : ""}${rangeText(r)} (${SRC[r.src]})`).join("; "),
        d.runsN > MAX_RANGES ? ` \u2026and ${d.runsN - MAX_RANGES} more ranges` : ""),
      d.reqs.length ? small("nerd-ranges", "Requests: ", d.reqs.map(([a, b, bytes, ms], k) => `#${k + 1} pages ${a === b ? a : `${a}\u2013${b}`}, ${kb(bytes)}, ${fmtMs(ms)}`).join("; ")) : "") : small("nerd-capnote", "None."));
  const counters = el("details", {}, el("summary", {}, "Engine counters"),
    tbl(counterRows(d.counters).map(([a, b, c]) => [a, b, el("span", { class: "quiet" }, c)])),
    small("nerd-capnote", d.scanstatus ? "This build can count rows per loop, but this page does not show them yet." : "Per-loop row counts are not available in this build (SQLite was compiled without SQLITE_ENABLE_STMT_SCANSTATUS)."));
  const timing = el("details", {}, el("summary", {}, "Timing"), tbl(timingRows(d.ms)));
  const code = el("pre", { class: "nerd-code" });
  const bytecode = el("details", {}, el("summary", {}, "Bytecode (EXPLAIN)"), code);
  bytecode.addEventListener("toggle", async () => {
    if (!bytecode.open || code.dataset.done) return;
    code.dataset.done = "1";
    code.textContent = "Reading\u2026";
    try {
      const rows = await call("bytecode", { sql: o.x[i][0] });
      code.textContent = rows.map((r) => `${String(r[0]).padStart(3)} ${String(r[1]).padEnd(14)} ${r.slice(2, 7).map((x) => String(x ?? "")).join(" ")}  ${r[7] || ""}`.trimEnd()).join("\n") + (rows.length >= 400 ? "\n\u2026" : "");
    } catch (e) { code.textContent = `Could not list the bytecode: ${e.message}`; delete code.dataset.done; }
  });
  box.replaceChildren(head, small("nerd-sum", d.summary),
    small("nerd-capnote", `Warm re-run: the pages touched, not what a cold visit fetches; about ${d.cold} of them would be fetched cold (the rest come with the start-up fetch).`),
    pages, timing, counters, bytecode, err ? small("nerd-pl nerd-warn", err) : "");
}
/** Redraw one statement's buttons and boxes from its state. */
function paintStmt(o, i) {
  const v = views.get(o)?.[i];
  if (!v) return;
  const s = o.sql[i], st = v.st, full = o.x?.[i]?.[0], d = o.an?.[i], stored = s[3];
  const pb = planButton({ hasPlan: Boolean(s[2]), shown: st.planShown, busy: st.planBusy, kept: Boolean(full) });
  Object.assign(v.planBtn, { textContent: pb.label, disabled: pb.disabled, title: pb.tip });
  v.planBtn.setAttribute("aria-expanded", String(Boolean(s[2]) && st.planShown));
  const showPlan = (Boolean(s[2]) && st.planShown) || Boolean(st.planErr);
  v.planBox.hidden = !showPlan;
  if (showPlan) planBox(v.planBox, s[2], st.planErr);
  const block = analyzeBlock(full, Boolean(full));
  const ab = analyzeButton({ hasResult: Boolean(d || stored), shown: st.anShown, busy: st.anBusy, block });
  Object.assign(v.anBtn, { textContent: ab.label, disabled: ab.disabled, title: ab.tip });
  v.anBtn.setAttribute("aria-expanded", String(Boolean(d || stored) && st.anShown));
  v.why.textContent = block && !(d || stored) ? ` (analyze: ${block})` : "";
  const showAn = ((d || stored) && st.anShown) || Boolean(st.anErr);
  v.anBox.hidden = !showAn;
  if (showAn) analysisBox(v.anBox, o, i, d, stored, st.anErr);
}
/** Explain one statement of an entry (a click, or the automatic run); the plan is kept with the entry, so a saved visit shows it. */
async function explainOne(o, i) {
  const v = views.get(o)?.[i];
  if (!v) return;
  if (o.sql[i][2]) { v.st.planShown = true; return paintStmt(o, i); }
  const key = planKey(o, i);
  if (!key) return paintStmt(o, i);
  v.st.planBusy = true; v.st.planErr = "";
  paintStmt(o, i);
  try {
    let plan = plans.get(key);
    if (!plan) {
      const [sql, bind] = o.x[i];
      plan = planTree(await call("explain", { sql, bind }));
      plans.set(key, plan);
    }
    o.sql[i][2] = plan;
    v.st.planShown = true;
    scheduleSave();
  } catch (e) { v.st.planErr = `Could not explain: ${e.message}`; }
  v.st.planBusy = false;
  paintStmt(o, i);
}
/** The plan button: show the plan (explaining first when there is none yet), or hide / show again. */
function planClick(o, i) {
  const v = views.get(o)?.[i];
  if (!v) return;
  if (o.sql[i][2]) { v.st.planShown = !v.st.planShown; v.st.planErr = ""; return paintStmt(o, i); }
  explainOne(o, i);
}
/** Analyze: a click only; it runs the statement again and may fetch database pages. */
async function analyzeOne(o, i) {
  const v = views.get(o)?.[i], full = o.x?.[i];
  if (!v || !full?.[0] || v.st.anBusy) return;
  v.st.anBusy = true; v.st.anErr = ""; v.st.anShown = true;
  paintStmt(o, i);
  try {
    const d = digest(await call("analyze", { sql: full[0], bind: full[1] || [] }), normMap(boot?.btrees));
    (o.an ||= [])[i] = d;
    o.sql[i][3] = keptSummary(d);
    scheduleSave();
  } catch (e) { v.st.anErr = `Could not analyze: ${e.message}`; }
  v.st.anBusy = false;
  paintStmt(o, i);
}
function anClick(o, i) {
  const v = views.get(o)?.[i];
  if (!v) return;
  if (o.an?.[i] || o.sql[i][3]) { v.st.anShown = !v.st.anShown; v.st.anErr = ""; return paintStmt(o, i); }
  analyzeOne(o, i);
}
/** When the section opens: explain the newest operation's statements, one after the other (not the whole log). */
async function autoExplain(o) {
  if (!views.get(o)) return;
  for (let i = 0; i < o.sql.length; i++) if (!o.sql[i][2] && o.x?.[i]?.[0] && nerdEl.open) await explainOne(o, i);
}
function scheduleSave() { clearTimeout(saveTimer); saveTimer = setTimeout(() => nerd.save(), 1000); }
function nerdOp(o) {
  const items = o.sql.map((s, i) => {
    const planBtn = el("button", { type: "button", class: "ghost nerd-explain", onclick: () => planClick(o, i) });
    const anBtn = el("button", { type: "button", class: "ghost nerd-explain", onclick: () => anClick(o, i) });
    const why = el("span", { class: "nerd-ms nerd-why" });
    const pBox = el("div", { class: "nerd-box nerd-plan", role: "group", "aria-label": "Query plan", hidden: true });
    const aBox = el("div", { class: "nerd-box nerd-an", role: "group", "aria-label": "Analyze result", hidden: true });
    return { st: { planShown: Boolean(s[2]), planBusy: false, planErr: "", anShown: Boolean(o.an?.[i] || s[3]), anBusy: false, anErr: "" },
      planBtn, anBtn, why, planBox: pBox, anBox: aBox,
      li: el("li", {}, el("code", {}, s[0]), " ", el("span", { class: "nerd-ms" }, fmtMs(s[1])), " ", planBtn, anBtn, why, pBox, aBox) };
  });
  views.set(o, items);
  o.sql.forEach((_, i) => paintStmt(o, i));
  const sqlMore = o.sqlN > o.sql.length ? [el("li", { class: "nerd-more" }, `\u2026and ${o.sqlN - o.sql.length} more statements`)] : [];
  const netMore = o.netN > o.net.length ? [el("li", { class: "nerd-more" }, `\u2026and ${o.netN - o.net.length} more fetches`)] : [];
  return el("li", { class: "nerd-op" }, el("details", {},
    el("summary", {}, el("span", { class: "nerd-time" }, clock(o.t)), " ", opLine(o)),
    o.sql.length || o.net.length ? el("ol", { class: "nerd-sql" },
      ...o.net.map(([a, b, ms]) => el("li", {}, el("span", { class: "nerd-net" }, `fetched database page${a === b ? ` ${a}` : `s ${a}-${b}`}`), " ", el("span", { class: "nerd-ms" }, fmtMs(ms)))),
      ...netMore, ...items.map((it) => it.li), ...sqlMore) : null));
}
function nerdAdd(e) {
  const list = document.getElementById("nerdops");
  if (!list) return;
  const row = nerdOp(e);
  list.prepend(row);
  row.querySelector("details").open = true;
  autoExplain(e);
  while (list.children.length > MAX_OPS) list.lastChild.remove();
  document.getElementById("nerdempty")?.remove();
}
function nerdRender() {
  const v = nerd.visit, c = v.cache;
  const copied = el("span", { class: "nerd-msg small", role: "status" });
  const past = nerd.past.filter((x) => x.ops.length).reverse();
  document.getElementById("nerdbody").replaceChildren(
    el("p", { class: "quiet small" }, "Kept only in this browser (localStorage), the last 200 operations or about 200 kB, and never sent anywhere. Clear removes it."),
    el("h3", {}, "Page load, this visit"),
    v.stages.length ? el("table", { class: "nerd-table" }, el("tbody", {}, ...v.stages.map((r) => el("tr", {},
      el("th", { scope: "row" }, r.name), el("td", {}, r.ms === null || r.ms === undefined ? "\u2013" : fmtMs(r.ms)), el("td", { class: "quiet" }, r.note || ""))))) : el("p", { class: "quiet small" }, "Not finished yet."),
    el("h3", {}, "Operations, newest first"),
    el("ol", { id: "nerdops", class: "nerd-ops" }, v.ops.length ? [...v.ops].reverse().map(nerdOp) : el("li", { id: "nerdempty", class: "quiet small" }, "Nothing yet.")),
    el("h3", {}, "Cache"),
    c ? el("p", { class: "small" },
      `Build ${v.build || "unknown"}. `,
      c.persistent ? `Saved copy in this browser: ${c.kept === null || c.kept === undefined ? "not yet counted" : `${fmtN(Math.round(c.kept / (c.pageSize || 4096)))} database pages (${mb(c.kept)})`}, cap ${mb(c.cap)}. ` : "No saved copy in this browser (storage unavailable). ",
      `In memory: ${fmtN(c.memPages)} database pages.`) : el("p", { class: "quiet small" }, "Not opened yet."),
    el("div", { class: "nerd-actions" },
      el("button", { type: "button", class: "ghost", onclick: async () => {
        try { await navigator.clipboard.writeText(JSON.stringify(nerd.data(true), null, 1)); copied.textContent = "Copied as JSON."; } catch { copied.textContent = "Could not copy."; }
      } }, "Copy as JSON"),
      el("button", { type: "button", class: "ghost", onclick: () => { nerd.clear(); nerdRender(); } }, "Clear"),
      copied),
    ...(past.length ? [el("h3", {}, "Earlier visits")] : []),
    ...past.map((x) => el("details", { class: "nerd-visit" }, el("summary", {}, `${dateTime(x.t)}: ${x.ops.length} operations${x.build ? `, build ${x.build}` : ""}`),
      el("ol", { class: "nerd-ops" }, [...x.ops].reverse().map(nerdOp)))));
}
nerdEl.addEventListener("toggle", () => {
  if (!nerdEl.open) return;
  nerdRender();
  const first = document.querySelector("#nerdops > .nerd-op details"), newest = nerd.ops.at(-1);
  if (first && newest) { first.open = true; autoExplain(newest); } // the latest operation, lazily; the rest on a click
});

worker.onerror = (e) => show(el("p", { class: "error" }, `The search worker failed: ${e.message || "could not load"}`));

// ---------------------------------------------------------------------- small helpers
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
  const page = (s) => `${s.r}|${s.rid}|${s.v}|${s.q}`;
  const before = page(state);
  if ("r" in patch && !("rid" in patch)) patch = { rid: 0, b: "", ...patch }; // going to a record by id drops a pending rid
  // a new query starts with no facet filters (they were chosen for the old result set)
  if (patch.q !== undefined && patch.q !== state.q && !patch.f) patch = { ...patch, f: noFacets() };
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

// ---------------------------------------------------------------------- record links
// Every link to a record is a real address from the moment it is drawn, so "open in new tab", middle-click and "copy
// link" work. A result card knows its rid, not its cid (that is in the detail table, more pages to read), so the link
// starts as record/?rid=<n>&b=<build>; the record page resolves it and rewrites the address to record/?id=<cid>. rids
// change with every build, so the link carries the build's tag: a link from another build says "no record", never shows
// a different one. Hovering, focusing or touching a link then swaps it for its cid form (upgradeOne).
const buildTag = () => tagOf(boot);
const cidOfRid = new Map(); // rid -> cid, learned in this tab
const recHref = (rid) => (cidOfRid.has(rid) ? href(recordPatch(cidOfRid.get(rid))) : href({ r: "", rid, b: buildTag(), v: "" }));
/** An <a> to the record with this rid. Plain clicks navigate in the page; modified and middle clicks are the browser's. */
function recLink(rid, attrs, ...kids) {
  const a = el("a", { ...attrs, href: recHref(rid), "data-rl": rid, onclick: (e) => {
    if (!plainClick(e)) return;
    e.preventDefault();
    go(cidOfRid.has(rid) ? recordPatch(cidOfRid.get(rid)) : { r: "", rid, b: buildTag(), v: "" });
  } }, ...kids);
  if (!cidOfRid.has(rid)) for (const ev of ["pointerenter", "focus", "touchstart"]) a.addEventListener(ev, () => upgradeOne(a, rid), { passive: true });
  return a;
}
const asked = new Set();
/** The pointer reached a link (or it got focus, or a finger touched it): look this one record's cid up (one page read), so
 * "open in new tab" and "copy link" give the canonical address. Looking up a whole list at once read 2-3x the list's own bytes
 * (the cid sits in the wide detail rows), so it is done one link at a time, when someone is about to use it. */
function upgradeOne(a, rid) {
  if (cidOfRid.has(rid) || asked.has(rid)) return;
  asked.add(rid);
  call("cids", { rids: [rid] }).then((got) => {
    if (!got[rid]) return;
    cidOfRid.set(rid, got[rid]);
    for (const x of main.querySelectorAll(`a[data-rl="${rid}"]`)) x.href = href(recordPatch(got[rid]));
  }).catch(() => asked.delete(rid));
}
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
  const title = recLink(c.rid, { class: "title", "data-rid": c.rid }, rich(c.title || "(untitled)", { inline: true, words }));
  const snip = c.snip ? el("div", { class: "snip" }, rich(snippetOf(c.snip, words), { inline: true, words })) : null;
  // the source link sits beside the title, small; enrich() adds the record's other ids (DOI, arXiv, OpenAlex) there
  const tids = el("span", { class: "tids" }, safeUrl(c.url) ? external(c.url, linkLabel(c.url)) : null);
  return el("article", { class: "card", "data-rid": c.rid },
    chips(c),
    note ? el("span", { class: "tag" }, note) : null,
    el("div", { class: "tline" }, title, tids),
    c.who ? el("div", { class: "who" }, whoLinks(c.who)) : null,
    snip,
    copiesLine(c));
}

/** Under a hit: its folded copies (query.js foldCopies). Files of one repository are named by file ("also: REPORT_JP.pdf"). */
function copiesLine(c) {
  if (!c.copies?.length) return null;
  if (repoOf(c.url)) {
    return el("p", { class: "copies quiet small" }, "also: ",
      c.copies.map((x, i) => [i ? ", " : "", recLink(x.rid, {}, fileOf(x.url) || `copy ${i + 1}`)]));
  }
  return el("p", { class: "copies quiet small" }, `${c.copies.length} more ${c.copies.length === 1 ? "page" : "pages"} with this title from ${SOURCE[c.source] || c.source}: `,
    c.copies.map((x, i) => [i ? ", " : "", recLink(x.rid, {}, `copy ${i + 1}`)]));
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
      cidOfRid.set(c.rid, g.cid);
      node.querySelector("a.title").href = href(recordPatch(g.cid));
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
  input.value = boxText(state.q, state.f);
  document.body.classList.toggle("mini", Boolean(state.r || state.rid || state.v));
  document.getElementById("classes").inert = Boolean(state.r || state.rid || state.v);
  for (const cb of document.querySelectorAll("#classes input")) cb.checked = state.c.includes(cb.value);
  // a new search keeps the last counts (dimmed) until its own arrive: resetting them first made the row jump twice
  if (state.q.trim() && !state.r && !state.rid && !state.v) { document.getElementById("classes").classList.add("stale"); }
  else for (const n of document.querySelectorAll("#classes .n")) {
    const c = boot.classes.find((x) => x.key === n.dataset.key);
    n.textContent = fmtN(c.n);
    n.classList.remove("hits");
  }
  for (const a of document.querySelectorAll("nav a[data-view]")) a.classList.toggle("here", a.dataset.view === (state.v || (state.q || state.r ? "search" : "")));
  document.getElementById("sqlbtn").setAttribute("aria-pressed", String(state.adv));
  document.getElementById("adv").hidden = !state.adv;
}
function showCounts(res) {
  const got = res.classes || {};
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
        navLink({ v: "about", r: "", q: "" }, "About the data"), "."), advSearch()),
    el("section", { class: "examples" },
      el("h2", {}, "Try these queries"),
      el("ul", {}, EXAMPLES.map(([q, why, cats]) => el("li", {},
        navLink({ q, r: "", v: "", c: cats || [...defaults] }, syntax(q), "ex"),
        el("span", { class: "why" }, why))))));
  done();
}

// ---------------------------------------------------------------------- search
/** "Did you mean author:Terras (2 papers: Riho Terras 2)?" for a bare word that is the surname of 2+ papers' authors. */
function suggestion(res) {
  const s = (res.suggest || [])[0];
  if (!s || /\bauthor:/i.test(state.q)) return null;
  const q = asAuthorQuery(state.q, s.word);
  const papers = `${fmtN(s.n)} ${s.n === 1 ? "paper" : "papers"}`;
  const who = s.names.length === 1 ? `${papers} by ${s.names[0][0]}`
    : `${papers}: ${s.names.map(([n, k]) => `${n} ${k}`).join(", ")}`;
  return el("p", { class: "suggest" }, "Did you mean ",
    navLink({ q, r: "", v: "", c: ["papers"], f: noFacets() }, `author:${s.word}`, "sq"), ` (${who})?`);
}

async function doSearch(offset = 0) {
  const mine = ++current;
  const { q, any, text, f } = state;
  if (!offset) busy();
  await ready;
  const res = await call("search", { q, chosen: state.c, offset, text, any, f });
  if (mine !== current) return;
  const words = highlightWords(q);
  lastSql = res.sql || "";
  fillSql();
  const more = res.more ? el("button", { class: "more", onclick: () => doSearch(offset + 20) }, "Show 20 more") : null;
  const nf = facetCount(f);
  const nodes = [
    !offset ? advSearch() : null,
    !offset ? suggestion(res) : null,
    res.relaxed && res.hits.length ? el("p", { class: "quiet" }, "No record has every word; showing records with any of them.") : null,
    res.exact.length ? el("h2", {}, "Exact id") : null,
    res.exact.map((c) => card(c, { note: "exact id", words })),
    foldCopies(res.hits).map((c) => card(c, { words })),
    !res.exact.length && !res.hits.length && !offset
      ? el("p", { class: "quiet empty" }, nf
        ? ["Nothing matches with these filters. ", navLink({ f: noFacets() }, "Clear the filters"), "."]
        : "Nothing found in the ticked categories. Try fewer words, or tick a category whose count above is not zero.") : null,
    more,
    res.idOnly ? el("button", { class: "more", onclick: () => go({ text: true }) }, "Also search the text for this") : null,
    res.few ? el("button", { class: "more", onclick: () => go({ any: true }) }, "Show records with any of the words") : null,
  ];
  if (offset) {
    main.querySelector("button.more")?.remove();
    main.querySelector(".results").append(...nodes.flat(Infinity).filter(Boolean));
  } else {
    const old = main.querySelector("aside.facets");
    show(el("div", { class: `serp${res.idOnly ? " nofacets" : ""}` }, res.idOnly ? null : old || facetBox(), el("div", { class: "results" }, nodes)));
  }
  done();
  if (!offset && !res.idOnly) {
    call("counts", { q, any: any || res.relaxed, chosen: state.c, f }).then((got) => {
      if (mine !== current) return;
      showCounts(got);
      fillFacets(got);
    }, () => {});
  }
  enrich([...res.exact, ...res.hits], words, mine).catch((e) => console.warn("could not enrich the hits", e)); // optional extras
}

// ---------------------------------------------------------------------- advanced search (the filter state as a form)
/** The same filter state as the box operators and the facets, as a form (hidden by default, prefilled). */
function advSearch() {
  const f = state.f || noFacets();
  const field = (lab, node) => el("label", { class: "af" }, el("span", {}, lab), node);
  const select = (name, opts, cur) => el("select", { name }, el("option", { value: "" }, "any"),
    opts.map(([v, t]) => el("option", { value: v, selected: cur === v }, t)));
  const kinds = Object.keys(KIND).map((k) => [k, KIND[k]]);
  const sources = Object.keys(boot.sources || {}).filter((k) => k).map((k) => [k, SOURCE[k] || k]);
  const trusts = Object.keys(TRUST).map((k) => [k, TRUST[k][2]]);
  const form = el("form", { class: "advform", onsubmit: (e) => {
    e.preventDefault();
    const d = new FormData(form);
    const g = (k) => String(d.get(k) || "").trim();
    const y0 = g("y0"), y1 = g("y1");
    const next = { ...noFacets(), author: f.author,
      kind: g("kind") ? [g("kind")] : [], source: g("source") ? [g("source")] : [], trust: g("trust") ? [g("trust")] : [],
      year: y0 || y1 ? [Number(y0 || 0), Number(y1 || 9999)] : null, lean: g("lean"), venue: g("venue") ? [g("venue")] : [] };
    const words = splitQuery(g("words"));
    go({ q: words.text, f: { ...next, ...Object.fromEntries(Object.entries(words.f).filter(([, v]) => (Array.isArray(v) ? v.length : v))) },
      r: "", v: "", any: false, text: false, sql: "" });
  } },
    field("Words", el("input", { name: "words", type: "text", value: state.q, placeholder: "stopping time, author:Terras" })),
    field("Kind", select("kind", kinds, f.kind[0])),
    field("Status", select("trust", trusts, f.trust[0])),
    field("Source", select("source", sources, f.source[0])),
    el("div", { class: "af" }, el("span", { id: "af-year" }, "Years"),
      el("span", { class: "yrs" }, el("input", { name: "y0", type: "number", min: "1800", max: "2100", value: f.year?.[0] || "", placeholder: "from", "aria-labelledby": "af-year" }),
        "\u2013", el("input", { name: "y1", type: "number", min: "1800", max: "2100", value: f.year && f.year[1] < 9999 ? f.year[1] : "", placeholder: "to", "aria-label": "to year" }))),
    field("Lean", select("lean", [["has", "has Lean"], ["is", "is Lean"]], f.lean)),
    field("Venue", el("input", { name: "venue", type: "text", value: f.venue[0] || "", placeholder: "Acta Arithmetica" })),
    el("div", { class: "afbar" }, el("button", {}, "Search"),
      el("span", { class: "quiet small" }, "The same filters as the operators in the box (", el("code", {}, "kind:paper year:1970..1990 has:lean"), ") and the facets beside the results.")));
  return el("details", { class: "advsearch", open: false }, el("summary", {}, "Advanced search"), form);
}

// ---------------------------------------------------------------------- facets (live counts on the result set)
const KIND = { paper: "Paper", preprint: "Preprint", manuscript: "Manuscript", webpage: "Web page", "repo-doc": "Repository",
  note: "Project note", part: "Part", "lean-file": "Lean file", decl: "Lean declaration", package: "Lean package",
  family: "Atlas family", row: "Atlas row", conjecture: "Conjecture", lemma: "Lemma", theorem: "Theorem", memo: "Memo" };
const label = (map, v) => (map[v] ? (Array.isArray(map[v]) ? map[v][2] : map[v]) : String(v).replace(/[-_]/g, " ").replace(/^./, (c) => c.toUpperCase()));
const FACET_TOP = 8;

/** The facet column: drawn at once with its heading, so the counts arriving later do not move the results. */
function facetBox() {
  const wide = matchMedia("(min-width: 900px)").matches;
  return el("aside", { class: "facets", "aria-label": "Filter the results" },
    el("details", { open: wide || facetCount(state.f) > 0 },
      el("summary", {}, "Filters", facetCount(state.f) ? el("span", { class: "fn" }, ` (${facetCount(state.f)})`) : null),
      el("div", { class: "fbody" }, el("p", { class: "quiet small" }, "Counting\u2026"))));
}

function setFacet(patch) {
  go({ f: { ...noFacets(), ...state.f, ...patch } });
}

function facetList(title, dim, counts, labels, keyName) {
  const sel = new Set(state.f[dim]);
  const items = Object.entries(counts).sort((a, b) => b[1] - a[1] || String(a[0]).localeCompare(String(b[0])));
  const shown = items.slice(0, FACET_TOP);
  for (const v of sel) if (!shown.some(([k]) => k === v)) shown.push([v, counts[v] || 0]);
  if (items.length < 2 && !sel.size) return null; // one value says nothing about the result set
  return el("fieldset", { class: "facet" }, el("legend", {}, title),
    shown.map(([v, n]) => el("label", { class: `fv${n ? "" : " zero"}` },
      el("input", { type: "checkbox", checked: sel.has(v), "data-fkey": `${dim}:${v}`, onchange: (e) => {
        const next = new Set(state.f[dim]);
        e.target.checked ? next.add(v) : next.delete(v);
        setFacet({ [dim]: [...next] });
      } }),
      el("span", { class: "fl" }, labels(v)), el("span", { class: "fc" }, fmtN(n)))),
    items.length > FACET_TOP ? el("p", { class: "quiet small" }, `and ${fmtN(items.length - FACET_TOP)} more ${keyName}`) : null);
}

function yearFacet(dec) {
  const ds = Object.entries(dec).map(([d, n]) => [Number(d), n]).sort((a, b) => a[0] - b[0]);
  const y = state.f.year;
  if (!ds.length && !y) return null;
  const top = Math.max(1, ...ds.map(([, n]) => n));
  const pick = (d) => {
    if (!y) return setFacet({ year: [d, d + 9] });
    if (y[0] === d && y[1] === d + 9) return setFacet({ year: null });
    setFacet({ year: [Math.min(y[0], d), Math.max(y[1], d + 9)] });
  };
  return el("fieldset", { class: "facet years" }, el("legend", {}, "Year"),
    y ? el("p", { class: "frange" }, `${y[0] || "any"}\u2013${y[1] >= 9999 ? "now" : y[1]} `,
      el("button", { type: "button", class: "linkish", "data-fkey": "year:clear", onclick: () => setFacet({ year: null }) }, "clear")) : null,
    el("ul", { class: "decades" }, ds.map(([d, n]) => {
      const on = y && d + 9 >= y[0] && d <= y[1];
      return el("li", {}, el("button", { type: "button", class: "dec", "aria-pressed": String(Boolean(on)), "data-fkey": `year:${d}`,
        title: `${d}\u2013${d + 9}: ${fmtN(n)} records`, onclick: () => pick(d) },
        el("span", { class: "dl" }, `${d}s`),
        el("span", { class: "bar", "aria-hidden": "true" }, el("span", { "data-w": Math.max(3, Math.round((n / top) * 100)) })),
        el("span", { class: "fc" }, fmtN(n))));
    })));
}

/** has:lean (the record is Lean or Lean is attached to it) and is:lean (a Lean declaration or file): one choice. */
function leanFacet(n) {
  const cur = state.f.lean;
  if (!cur && (!n.has || n.has === n.total)) return null;
  const opt = (v, text, k) => el("label", { class: `fv${k ? "" : " zero"}` },
    el("input", { type: "checkbox", checked: cur === v, "data-fkey": `lean:${v}`, onchange: (e) => setFacet({ lean: e.target.checked ? v : "" }) }),
    el("span", { class: "fl" }, text), el("span", { class: "fc" }, fmtN(k)));
  return el("fieldset", { class: "facet" }, el("legend", {}, "Lean"),
    opt("has", "Has Lean", n.has), n.is && n.is !== n.has ? opt("is", "Is Lean", n.is) : cur === "is" ? opt("is", "Is Lean", n.is) : null);
}

function fillFacets(got) {
  const box = main.querySelector("aside.facets .fbody");
  if (!box) return;
  const fc = got.facets;
  if (!fc) { box.closest("aside").remove(); main.querySelector(".serp")?.classList.add("nofacets"); return; }
  const focused = document.activeElement?.dataset?.fkey;
  const auth = got.authorLabels || {};
  const nf = facetCount(state.f);
  const shown = [
    facetList("Kind", "kind", fc.kind, (v) => label(KIND, v), "kinds"),
    facetList("Status", "trust", fc.trust, (v) => label(TRUST, v), "statuses"),
    leanFacet(fc.lean),
    yearFacet(fc.decade),
    facetList("Author", "author", fc.author, (v) => auth[v] || v, "authors"),
    facetList("Venue", "venue", fc.venue, (v) => v, "venues"),
    facetList("Source", "source", fc.source, (v) => SOURCE[v] || v, "sources"),
  ].filter(Boolean);
  // nothing to narrow (no hits, or every facet has one value) and nothing chosen: no empty panel
  main.querySelector(".serp")?.classList.toggle("nofacets", !shown.length && !nf);
  box.replaceChildren(...[
    nf ? el("p", { class: "fclear" }, el("button", { type: "button", class: "linkish", onclick: () => go({ f: noFacets() }) },
      nf === 1 ? "Clear the filter" : `Clear all ${nf} filters`)) : null,
    ...shown,
    el("p", { class: "quiet small" }, "Counts are over the ticked categories."),
  ].filter(Boolean));
  for (const m of box.querySelectorAll(".bar > span")) m.style.width = `${m.dataset.w}%`;
  if (focused) box.querySelector(`[data-fkey="${CSS.escape(focused)}"]`)?.focus();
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
  const a = recLink(c.rid, { class: "rtitle" }, rich(c.title || "(untitled)", { inline: true }));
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
  const gone = () => { show(el("p", { class: "gone" }, "No record with that id. It may have left the index since the link was made; try a search.")); done(); };
  if (!state.r) { // record/?rid=<n>&b=<build>: valid only for the build it was made in
    const cid = await resolveRid(state, buildTag(), (rid) => call("cidOf", { rid }));
    if (mine !== current) return;
    if (!cid) return gone();
    cidOfRid.set(state.rid, cid);
    state = { ...state, r: cid, rid: 0, b: "" };
    history.replaceState(history.state, "", urlOf(state));
  }
  const r = await call("record", { cid: state.r });
  if (mine !== current) return;
  if (!r) return gone();
  const d = r.detail, c = r.card;
  setTitle(c.title || state.r);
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
      recLink(c.rid, { title: `Cited or mentioned by ${fmtN(c.hits)} records from ${fmtN(c.people)} authors` },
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

/** The sources of the index, grouped, with what each holds; counts come from the bootstrap (records per source). */
const SOURCE_GROUPS = [
  ["Papers, preprints and books", [
    ["corpus", "papers and preprints on the 3x+1 problem found through OpenAlex, with arXiv, Crossref and Zenodo ids, abstracts where their licence allows"],
    ["fringe", "the corpus's citation neighbourhood: papers it cites or that cite it"],
    ["ccc", "the ccchallenge bibliography (curated)"],
    ["erd", "Erdős-problems library entries"],
    ["missing", "works that indexed records cite but the index does not hold yet (title and id only)"],
  ]],
  ["Frontier and AI-written work (labelled AI-written where it is)", [
    ["github", "GitHub repositories on the problem: READMEs, papers and Lean files"],
    ["oam", "openai/math model-written manuscripts"],
    ["rst", "rStation papers"],
    ["pa", "ProofAtlas pages"],
    ["fm", "anthropics/formal-math"],
  ]],
  ["Lean and formal statements", [
    ["stacks", "AxiomMath's Lean formalisation of the Stacks Project (name, module, line, link to the source)"],
    ["fc", "google-deepmind/formal-conjectures: Lean statements of open problems with their docstrings"],
    ["aac", "AAC Lean result cards and files"],
    ["reservoir", "Reservoir Lean packages"],
    ["sc", "solved-conjectures results"],
    ["md", "mathdiscoveries.org results"],
    ["oeis", "OEIS sequences the project uses"],
  ]],
  ["The Principia Collatz project", [
    ["notes", "research notes posted on the project: metadata and a lead of one or two sentences"],
    ["parts", "parts: the project's units of work"],
    ["atlas", "the approach atlas: sufficient conditions, estimates, rated steps"],
    ["work", "memos and Lean files of this workspace's public repository"],
  ]],
];

function sourcesTable() {
  const n = boot.sources || {};
  return el("table", { class: "facts sources" }, el("tbody", {}, SOURCE_GROUPS.map(([group, rows]) => [
    el("tr", {}, el("th", { colspan: "3", scope: "colgroup", class: "sg" }, group)),
    rows.filter(([k]) => n[k]).map(([k, what]) => el("tr", {},
      el("th", { scope: "row" }, navLink({ q: "", f: { ...noFacets(), source: [k] }, r: "", v: "", c: boot.classes.map((x) => x.key) }, SOURCE[k] || k)),
      el("td", { class: "num" }, fmtN(n[k])), el("td", {}, what))),
  ])));
}

/** A query as a link to its search (every category ticked when cats is "all"). */
const qlink = (q, cats) => navLink({ q, r: "", v: "", f: noFacets(), c: cats === "all" ? boot.classes.map((x) => x.key) : [...defaults] }, el("code", {}, q), "ex");

function about() {
  current++;
  const li = (...kids) => el("li", {}, ...kids);
  show(el("section", { class: "about" },
    el("h2", {}, "About Farmhand"),
    el("p", {}, "Farmhand searches the literature around the Collatz (3x+1) problem and the work of the ",
      external(PROJECT, "Principia Collatz project"), ": papers and their abstracts, the project's research notes, Lean declarations, ",
      "formal conjectures and the approach atlas, with the citations and mentions between them."),
    el("p", {}, "It has no server. The page opens one SQLite file with SQLite compiled to WebAssembly and reads only the parts a search needs, ",
      "over HTTP range requests. The footer shows what each step downloaded."),

    el("h3", {}, "Sources"),
    el("p", {}, "Records per source in this build; a source name lists its records. The paper corpus is refreshed nightly, ",
      "and the index is rebuilt and published as a new versioned snapshot."),
    sourcesTable(),
    el("p", { class: "quiet small" }, "Links between records: a note citing or mentioning a paper, a paper's references, a Lean declaration formalizing a statement, a part a memo belongs to. Full texts, PDFs and note bodies are not included; every record links to its source."),

    el("h3", {}, "Why not just Google Scholar?"),
    el("ul", { class: "why" },
      li(el("b", {}, "Maps are words. "), "Before indexing, every spelling of a map ax+b becomes one token: ", qlink("3x+1"), ", ", el("code", {}, "3n+1"),
        " and ", el("code", {}, "3 x + 1"), " are the same word, and ", qlink("3x+5"), " or ", qlink("5x-1"), " find only that map, not every 3, x and 5. ",
        "Square roots fold too (", el("code", {}, "\u221a3"), ", ", el("code", {}, "sqrt 3"), " and \u201csquare root of 3\u201d meet), and accents and dashes are folded, so ",
        qlink("Lévy"), " finds Levy."),
      li(el("b", {}, "One card per work. "), "The same paper from the corpus, the ccchallenge list and a cited stub is merged into one record with all its ids. ",
        "Web pages of one site with the same title fold into one result, and AI-written pages rank below papers at the same match."),
      li(el("b", {}, "The frontier, labelled. "), "GitHub repositories, Zenodo deposits, Lean packages and model-written manuscripts are indexed as they appear, ",
        "each with a status: peer-reviewed, curated, preprint, unreviewed, AI-written. Filter by it: ", qlink("collatz trust:refereed"), "."),
      li(el("b", {}, "Lean beside the papers. "), "Lean declarations and files sit in the same index as the statements they formalize: ",
        qlink("stopping time has:lean", "all"), " keeps the records that are Lean or have Lean attached."),
      li(el("b", {}, "The project's notes, linked. "), "Each research note links to the papers it cites or mentions, so a paper's page shows who in the project uses it, ",
        "and Related lists the papers cited together with it. PageRank on this graph gives the most central papers a small boost in the ranking."),
      li(el("b", {}, "Authors. "), "A bare surname suggests the author search (", qlink("Terras"), " offers ", el("code", {}, "author:Terras"), "), and an author's own paper outranks pages that only mention the name."),
      li(el("b", {}, "New finds. "), navLink({ v: "almanac", r: "", q: "" }, "The Farmhand's Almanac"), " lists new papers day by day, and its ",
        external(FEED, "Atom feed"), " carries new notes too.")),

    el("h3", {}, "Search syntax"),
    el("table", { class: "facts ops" }, el("tbody", {},
      [["Terras stopping time", "every word, stemmed (stopping, stops, stopped)"],
        ['"parity vector"', "the words next to each other"],
        ["title:cycl*", "a prefix, in one column (title:, author:, text:)"],
        ["Krasikov OR Lagarias density", "either word"],
        ["collatz -lean", "leave a word out"],
        ["Lagarias year:1985..2000", "a year or range (year:2020.. for 2020 on)"],
        ["kind:preprint source:corpus", "a kind (paper, preprint, webpage, decl, note, ...) and a source"],
        ["collatz trust:curated", "a status: refereed, curated, preprint, unreviewed, ai-written"],
        ["parity is:lean", "Lean declarations and files; has:lean also keeps records with Lean attached"],
        ['venue:"Acta Arithmetica"', "a journal or venue (a part of its name is enough)"],
        ["10.4064/aa-30-3-241-252", "a DOI, arXiv id, note id, Stacks tag or Lean name opens its record"]]
        .map(([q, what]) => el("tr", {}, el("th", { scope: "row" }, qlink(q, /lean/.test(q) ? "all" : "")), el("td", {}, what))))),
    el("p", { class: "quiet small" }, "The filters typed in the box, the facets beside the results and the Advanced search form are the same filters: each writes the same address."),

    el("h3", {}, "Data and code"),
    el("ul", {},
      li(external(HF, "Hugging Face dataset"), ": this database (unified_public.sqlite) and the same records as JSON lines and Parquet."),
      li(external(`${REPO}/releases/tag/index-latest`, "GitHub release index-latest"), ": the snapshot (unified_public.jsonl.gz) and its manifest."),
      li(external(REPO, "Public repository"), ": the code that builds the index and this page."),
      li(external(FEED, "The Farmhand's Almanac feed"), " (Atom): new papers and notes as they arrive."),
      li(el("a", { href: "llms.txt" }, "llms.txt"), ": for agents and scripts. The schema, the search syntax and example SQL; query the file directly instead of scraping this page.")),
    el("h3", {}, "This build"),
    buildFacts(),
    el("h3", {}, "The name"),
    el("p", {}, "The name Collatz is said to come from the Upper Sorbian ", el("i", { lang: "hsb" }, "h\u00f3lc"), ": boy, apprentice, farmhand.")));
  done();
}

// ---------------------------------------------------------------------- advanced mode
const sqlBox = document.getElementById("sql");
const sqlHl = document.getElementById("sqlhl");
function fillSql() {
  if (!state.adv) return;
  setupSqlHelp();
  if (state.sql) { if (sqlBox.value !== state.sql) sqlBox.value = state.sql; paintSql(); return; }
  sqlBox.value = lastSql
    ? `${lastSql}\n-- then the page reads the rows: SELECT ${"rid, title, who, date, url, snip"} FROM card WHERE rid IN (...)`
    : "SELECT k, v FROM meta";
  paintSql();
}

/** Very small SQL highlighting: a <pre> of spans under the transparent textarea (text nodes only, no library). */
const SQL_TOKEN = /(--[^\n]*)|('(?:[^']|'')*'?)|("(?:[^"]|"")*"?)|\b(\d+(?:\.\d+)?)\b|\b(SELECT|FROM|WHERE|AND|OR|NOT|JOIN|LEFT|ON|USING|GROUP|BY|ORDER|LIMIT|OFFSET|AS|IN|IS|NULL|MATCH|BETWEEN|CASE|WHEN|THEN|ELSE|END|DESC|ASC|DISTINCT|WITH|UNION|LIKE|COUNT|HAVING|EXISTS)\b/gi;
function paintSql() {
  const text = sqlBox.value;
  const out = [];
  let at = 0;
  for (const m of text.matchAll(SQL_TOKEN)) {
    if (m.index > at) out.push(text.slice(at, m.index));
    const cls = m[1] ? "h-c" : m[2] ? "h-s" : m[3] ? "h-i" : m[4] ? "h-n" : "h-k";
    out.push(el("span", { class: cls }, m[0]));
    at = m.index + m[0].length;
  }
  out.push(text.slice(at), "\n");
  sqlHl.replaceChildren(...out);
  sqlHl.scrollTop = sqlBox.scrollTop;
  sqlHl.scrollLeft = sqlBox.scrollLeft;
}
sqlBox.addEventListener("input", paintSql);
sqlBox.addEventListener("scroll", () => { sqlHl.scrollTop = sqlBox.scrollTop; sqlHl.scrollLeft = sqlBox.scrollLeft; });

/** Preset queries: what SQL can do that the search box can't (grouping, NEAR, column filters, your own bm25 weights,
 * walking the links), each cheap over range requests. The per-category count is written from this build's rowid ranges. */
const W = "bm25(fts, 8.0, 3.0, 1.0, 6.0)";
const presets = () => [
  ["Papers per decade on \u201cstopping time\u201d", `SELECT substr(c.date, 1, 3) || '0s' AS decade, count(*) AS papers\nFROM fts JOIN card c ON c.rid = fts.rowid\nWHERE fts MATCH '"stopping time"' AND c.cls = 0 AND c.date <> ''\nGROUP BY decade ORDER BY decade`],
  ["NEAR: parity next to vector, and cycle", `-- NEAR(a b, k): the words at most k tokens apart\nSELECT c.title, c.date FROM fts JOIN card c ON c.rid = fts.rowid\nWHERE fts MATCH 'NEAR("parity" "vector", 2) AND "cycle"' AND c.cls = 0\nORDER BY ${W} LIMIT 10`],
  ["Matches per category, no rows read", `-- category = rowid range (bootstrap.json classes): counted from the FTS index alone\nSELECT CASE ${boot.classes.filter((c) => c.n > 0).map((c) => `WHEN fts.rowid BETWEEN ${c.lo} AND ${c.hi} THEN '${c.key}'`).join("\n  ")} END AS category,\n  count(*) AS n\nFROM fts WHERE fts MATCH 'title : "cycl" *' GROUP BY category ORDER BY n DESC`],
  ["Papers citing Terras 1976, most central first", `SELECT c.title, c.date, round(c.pr, 5) AS pagerank\nFROM ids i JOIN inl l ON l.rid = i.rid AND l.rel IN ('cites', 'refs') JOIN card c ON c.rid = l.other\nWHERE i.value = '10.4064/aa-30-3-241-252' AND c.cls = 0\nORDER BY c.pr DESC LIMIT 10`],
  ["Your own weights: surnames \u00d750", `-- bm25 weights per column: title, names, body, sur (the page uses 8, 3, 1, 6)\nSELECT c.title, c.who, c.date FROM fts JOIN card c ON c.rid = fts.rowid\nWHERE fts MATCH '"terras"' AND c.cls = 0\nORDER BY bm25(fts, 1.0, 1.0, 1.0, 50.0) LIMIT 10`],
  ["Lagarias papers on density (sur column)", `SELECT c.title, c.date FROM fts JOIN card c ON c.rid = fts.rowid\nWHERE fts MATCH 'sur : "lagarias" AND "density"' AND c.cls = 0\nORDER BY c.date`],
  ["Most central papers", `SELECT rid, title, who, date, round(pr, 5) AS pagerank FROM card WHERE cls = 0 ORDER BY pr DESC LIMIT 10`],
  ["Papers cited together with Tao 2019", `-- related: co-cited records, with how many citers (via) and an example citer\nSELECT o.title, round(r.w, 3) AS w, r.via, e.title AS example_citer\nFROM related r JOIN card o ON o.rid = r.other LEFT JOIN card e ON e.rid = r.ex\nWHERE r.rid = (SELECT rid FROM ids WHERE value = '1909.03562' LIMIT 1)\nORDER BY r.n LIMIT 10`],
  ["Papers by status, oldest of each", `SELECT trust, count(*) AS papers, min(date) AS oldest FROM card WHERE cls = 0 GROUP BY trust ORDER BY papers DESC`],
  ["Most prolific authors", `SELECT surname_norm, sum(n) AS papers FROM author GROUP BY surname_norm ORDER BY papers DESC LIMIT 10`],
  ["Build metadata", `SELECT k, v FROM meta`],
];
let sqlHelpDone = false;
function setupSqlHelp() {
  if (sqlHelpDone) return;
  sqlHelpDone = true;
  document.getElementById("sqlpresets").replaceChildren(el("span", { class: "quiet small" }, "What the box can\u2019t do: "),
    ...presets().map(([name, q]) => el("button", { type: "button", class: "preset", onclick: () => {
      sqlBox.value = q;
      paintSql();
      runSql();
    } }, name)));
  const ref = document.getElementById("sqlref");
  ref.addEventListener("toggle", async () => {
    if (!ref.open || ref.dataset.done) return;
    ref.dataset.done = "1";
    await ready;
    const tables = await call("schema", {});
    document.getElementById("sqlrefbody").replaceChildren(el("dl", { class: "sqlref" },
      tables.map((t) => [el("dt", {}, el("code", {}, t.name)), el("dd", {}, el("code", {}, t.cols.join(", ")))])),
      el("p", { class: "quiet" }, "What each column holds: ", el("a", { href: "llms.txt" }, "llms.txt"), ", section Schema."));
  });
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
          ? recLink(v, {}, String(v))
          : v === null ? el("span", { class: "quiet" }, "NULL") : String(v).slice(0, 300)))))))));
  } catch (e) {
    out.replaceChildren(el("p", { class: "error" }, e.message));
  }
  done();
}

// ---------------------------------------------------------------------- routing
/** The tab title says what the page shows: the search words, the record's title, else the page's own name. */
const PAGE_TITLES = { almanac: "The Farmhand's Almanac \u00b7 Farmhand", about: "About \u00b7 Farmhand", "": "Farmhand: a Collatz literature index" };
const setTitle = (what) => {
  document.title = what ? `${what.length > 70 ? `${what.slice(0, 69)}\u2026` : what} \u00b7 Farmhand` : PAGE_TITLES[state.v] || PAGE_TITLES[""];
};

function route() {
  syncControls();
  setTitle(!state.r && !state.rid && !state.v && (state.q.trim() || facetCount(state.f)) ? boxText(state.q, state.f) : "");
  delete document.body.dataset.done;
  let p;
  if (state.r || state.rid) p = doRecord();
  else if (state.v === "almanac") p = doAlmanac();
  else if (state.v === "about") return about();
  else if (state.q.trim() || facetCount(state.f)) p = doSearch();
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
  const old = staleDays(meta.built_at || boot.built_at);
  if (old) { // a dead-man's switch for the nightly: the page is the only place anyone would see that it stopped
    f.append(" ", el("strong", { class: "stale", id: "stale", role: "status" },
      `This index is ${old} days old: the nightly refresh may have stopped.`));
  }
  if (newer) { // the background check found another build: it opens on the next load
    const again = el("a", { href: location.href }, "Reload");
    again.addEventListener("click", (e) => { e.preventDefault(); location.reload(); });
    f.append(" ", el("span", { class: "quiet small", id: "newer" }, "A newer index is available. ", again, "."));
  }
}

/** The bootstrap next to the database, then the database. HF tags each upload with its version: prefer that fixed file, so a
 * nightly replacement can't change pages under an open tab; fall back to the address as given. A saved copy of the
 * bootstrap (boot.js) opens the last build at once; the network's is checked in the background (a newer build: a notice). */
async function start() {
  const first = new URLSearchParams(location.search);
  const dbUrl = new URL(first.get("db") || DB_URL, ROOT);
  const bootUrl = new URL("bootstrap.json", dbUrl);
  let storage = null;
  try { storage = localStorage; } catch { /* storage refused: no saved copy */ }
  const tRead = performance.now();
  const hasSaved = Boolean(readSaved(storage, bootUrl.href));
  const fetchBoot = async () => {
    const t0 = performance.now();
    const blocking = !hasSaved && !boot; // only the wait for a first description is a stage of the start-up
    if (blocking) {
      waiting.begin(0, "boot", t0);
      waiting.note(0, [{ k: "stage", name: "boot", n: 1 }]);
      ticking();
    }
    try {
      const r = await fetch(bootUrl, { cache: "no-cache" });
      if (!r.ok) throw new Error(`bootstrap.json: HTTP ${r.status}`);
      return await r.json();
    } finally {
      if (blocking) { bootMs = Math.round(performance.now() - t0); waiting.end(0); }
    }
  };
  const applyBoot = () => {
    defaults = boot.classes.filter((c) => c.default).map((c) => c.key);
    meta = { version: boot.version, built_at: boot.built_at, release: boot.release, git_commit: boot.git_commit,
      git_short: (boot.git_commit || "").slice(0, 10), builder: boot.builder, records: boot.records };
  };
  const flow = openIndex({
    storage, url: bootUrl.href, fetchBoot,
    open: async (b) => {
      const skew = schemaSkew(b, MAX_WEB_SCHEMA); // a database newer than this page: say so instead of misreading it
      if (skew) throw Object.assign(new Error(skew), { skew: true });
      boot = b;
      const pinned = /\/resolve\/main\//.test(dbUrl.href) && /^[\w.-]+$/.test(boot.version)
        ? dbUrl.href.replace("/resolve/main/", `/resolve/${boot.version}/`) : null;
      try {
        if (pinned) return await call("open", { dbUrl: pinned, boot, pinned: true });
      } catch (e) { console.warn("pinned version unavailable", e); }
      // not pinned: the worker fetches page 0 and refuses ("stale-bootstrap") when it isn't this build
      return call("open", { dbUrl: dbUrl.href, boot, pinned: false });
    },
    onNewer: (b) => { newer = b; footer(); },
    onChecked: (how) => { bootCheck = how; const row = nerd.visit.stages?.[0]; if (row) row.note = bootNote(); },
  });
  const got = await flow.first;
  boot = got.boot;
  bootFrom = got.from;
  if (got.from === "saved") bootMs = Math.round(performance.now() - tRead);
  applyBoot();
  upgradeOld();
  state = here();
  checkboxes();
  footer();
  ready = flow.ready.then((r) => {
    if (r.retried) { boot = r.boot; bootFrom = r.from; newer = null; applyBoot(); footer(); }
    return r.info;
  });
  ready.then((info) => {
    meta = { ...meta, ...(info?.meta || {}) };
    footer();
    document.getElementById("status").textContent = "Index ready. ";
    if (info?.timing) document.getElementById("status").dataset.timing = JSON.stringify(info.timing); // ms per opening step (worker.js open)
  }, (e) => show(el("p", { class: "error" }, e?.skew ? e.message : `Could not open the database: ${e.message}`)));
  route();
  requestAnimationFrame(() => requestAnimationFrame(() => document.body.classList.remove("boot")));
}

// ---------------------------------------------------------------------- controls
document.getElementById("form").addEventListener("submit", (e) => {
  e.preventDefault();
  const { text: q, f } = splitQuery(input.value.trim());
  // the box holds every filter but the author facet, which a search for the same words keeps
  go({ q, r: "", v: "", any: false, text: false, sql: "", f: { ...f, author: q === state.q ? state.f.author : [] } });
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
