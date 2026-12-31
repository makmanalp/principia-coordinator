"""Farmhand's page: record links (site/links.js, query.js rid state) and the persistent page cache (site/pagestore.js).

The page's own modules run under node (no DOM needed); app.js is covered by source checks for the two bugs of 30 Dec:
record links that were `href="#"` (right-click "open in new tab" went to the homepage) and a page cache that died with
every reload.
"""

from __future__ import annotations

import json
import re
import shutil
import subprocess
from pathlib import Path
from typing import Any

import pytest

SITE = Path(__file__).resolve().parent.parent / "site"
needs_node = pytest.mark.skipif(not shutil.which("node"), reason="node not installed")


def run_node(tmp_path: Path, body: str) -> Any:
    """Run `body` (ES module code, printing one JSON line) next to copies of the site's modules."""
    for name in (
        "query.js",
        "links.js",
        "pagestore.js",
        "progress.js",
        "statslog.js",
        "analyze.js",
        "boot.js",
        "net.js",
    ):
        text = (SITE / name).read_text()
        for dep in ("query", "progress"):
            text = text.replace(f"./{dep}.js", f"./{dep}.mjs")
        (tmp_path / name.replace(".js", ".mjs")).write_text(text)
    (tmp_path / "t.mjs").write_text(body)
    out = subprocess.run(
        ["node", str(tmp_path / "t.mjs")],
        capture_output=True,
        text=True,
        timeout=60,
        check=True,
    )
    return json.loads(out.stdout.strip().splitlines()[-1])


# ---------------------------------------------------------------------- links (bug 1)
def test_no_record_link_is_a_bare_hash() -> None:
    """`<a href="#">` resolves to the site root under <base>: right-click, middle-click and copy-link gave the homepage."""
    src = (SITE / "app.js").read_text()
    assert not re.search(r"href:\s*[\"']#[\"']", src)
    assert (
        'call("cidOf"' in src and src.count('call("cidOf"') == 1
    )  # only the rid resolver asks for a cid on click


def test_every_record_link_goes_through_recLink() -> None:
    """card(), row(), the copy-N links, the top notes and the SQL grid all draw record links with recLink."""
    src = (SITE / "app.js").read_text()
    for fn in ("function card(", "function row(", "function topNotes("):
        body = src[src.index(fn) :]
        assert "recLink(" in body[:2500], fn
    assert "recLink(x.rid" in src and "recLink(v, {}" in src
    # a modified click must reach the browser: the handler returns before preventDefault
    assert "if (!plainClick(e)) return;" in src


@needs_node
def test_plain_click_only_and_stale_rid_links(tmp_path: Path) -> None:
    out = run_node(
        tmp_path,
        """
import { buildTag, plainClick, resolveRid } from './links.mjs';
const boot = { sha256: 'abcdef0123456789ffff', bytes: 5 };
const tag = buildTag(boot);
const lookup = async (rid) => (rid === 7 ? 'openalex:W7' : undefined);
console.log(JSON.stringify({
  tag,
  noSha: buildTag({ bytes: 99 }),
  clicks: [{}, { button: 1 }, { metaKey: true }, { ctrlKey: true }, { shiftKey: true }, { altKey: true },
           { defaultPrevented: true }].map(plainClick),
  ok: await resolveRid({ rid: 7, b: tag }, tag, lookup),
  stale: await resolveRid({ rid: 7, b: 'other' }, tag, lookup),
  noBuild: await resolveRid({ rid: 7, b: '' }, tag, lookup),
  noRid: await resolveRid({ rid: 99, b: tag }, tag, lookup),
  zero: await resolveRid({ rid: 0, b: tag }, tag, lookup),
}));
""",
    )
    assert out["tag"] == "abcdef0123"
    assert out["noSha"] == "b99"
    assert out["clicks"] == [True, False, False, False, False, False, False]
    assert out["ok"] == "openalex:W7"
    # a link made in another build, or without a tag, or for a missing rid, finds nothing: the "No record" page
    assert out["stale"] is None and out["noBuild"] is None
    assert out["noRid"] is None and out["zero"] is None


@needs_node
def test_rid_links_round_trip_in_the_address(tmp_path: Path) -> None:
    out = run_node(
        tmp_path,
        """
import * as q from './query.mjs';
const P = ['papers'];
const st = q.readState('record', '?rid=589&b=1ec6b267ea&q=terras', P);
const both = q.readState('record', '?id=openalex:W1&rid=5&b=x', P);
const off = q.readState('search', '?rid=5&b=x&q=a', P);
console.log(JSON.stringify({
  st: [st.rid, st.b, st.r, st.q],
  url: q.writeState(st, P),
  canon: q.writeState({ ...st, r: 'openalex:W1', rid: 0, b: '' }, P),
  both: [both.r, both.rid],
  off: [off.rid, off.r],
  path: q.writeState({ ...st, db: '/out/x.sqlite' }, P),
  plain: q.writeState(q.readState('record', '?id=openalex:W1', P), P),
}));
""",
    )
    assert out["st"] == [589, "1ec6b267ea", "", "terras"]
    assert out["url"] == "record/?rid=589&b=1ec6b267ea&q=terras"
    assert (
        out["canon"] == "record/?id=openalex:W1&q=terras"
    )  # the canonical address after resolving
    assert out["both"] == ["openalex:W1", 0]  # an id wins over a rid
    assert out["off"] == [0, ""]  # only the record page reads rid
    assert out["path"].endswith("&db=/out/x.sqlite")
    assert out["plain"] == "record/?id=openalex:W1"


# ---------------------------------------------------------------------- page cache (bug 2)
STORE_JS = """
import { PageStore, buildKey, idbBackend, sameBlock, CAP } from './pagestore.mjs';
const B = 8;   // block size of the tests
function backend() {
  const runs = new Map(), st = new Map();
  return { _runs: runs, _st: st,
    async stamps() { return [...st.values()].map((s) => ({ ...s })); },
    async runs(build) { return [...runs.values()].filter((r) => r.build === build).map((r) => ({ start: r.start, buf: r.buf })); },
    async write(rs, ss) { for (const r of rs) runs.set(r.key, r); for (const s of ss) st.set(s.key, s); },
    async remove(keys) { for (const k of keys) { runs.delete(k); st.delete(k); } },
  };
}
const buf = (n, v = 1) => new Uint8Array(n * B).fill(v);
"""


@needs_node
def test_page_cache_keeps_pages_across_opens_of_the_same_build(tmp_path: Path) -> None:
    out = run_node(
        tmp_path,
        STORE_JS
        + """
const be = backend();
const a = new PageStore(be, 'sha-1', B, 1e6);
await a.load();
a.note(0, buf(1, 7)); a.note(10, buf(3, 9));
await a.flush();
const b = new PageStore(be, 'sha-1', B, 1e6);
const runs = await b.load();
console.log(JSON.stringify({ runs: runs.map((r) => [r.start, r.buf.length / B, r.buf[0]]).sort((x, y) => x[0] - y[0]),
  total: b.total() / B, owner: [b.owner.get(11), b.owner.get(0), b.owner.get(5)] }));
""",
    )
    assert out["runs"] == [[0, 1, 7], [10, 3, 9]]
    assert out["total"] == 4 and out["owner"] == [10, 0, None]


@needs_node
def test_page_cache_refuses_a_different_build_and_drops_it(tmp_path: Path) -> None:
    """Pages of an older database must never be served: another build's entries are not loaded and are deleted."""
    out = run_node(
        tmp_path,
        STORE_JS
        + """
const be = backend();
const a = new PageStore(be, 'sha-old', B, 1e6);
await a.load(); a.note(0, buf(2, 5)); await a.flush();
const b = new PageStore(be, 'sha-new', B, 1e6);
const runs = await b.load();
console.log(JSON.stringify({ runs: runs.length, left: [...be._st.keys()], keyA: buildKey({ sha256: 'ab' }), keyB: buildKey({ bytes: 5, version: 'v' }),
  keyNone: buildKey({}), same: [sameBlock(buf(1), buf(1)), sameBlock(buf(1), buf(1, 2)), sameBlock(buf(1), buf(2)), sameBlock(undefined, buf(1))] }));
""",
    )
    assert out["runs"] == 0 and out["left"] == []
    assert (
        out["keyA"] == "sha256-ab"
        and out["keyB"] == "bytes-5-v"
        and out["keyNone"] is None
    )
    assert out["same"] == [True, False, False, False]


@needs_node
def test_page_cache_wipe_when_page_zero_differs(tmp_path: Path) -> None:
    """Same key but a changed file (page 0 differs from the network's): wipe() deletes this build's pages."""
    out = run_node(
        tmp_path,
        STORE_JS
        + """
const be = backend();
const a = new PageStore(be, 'k', B, 1e6);
await a.load(); a.note(0, buf(1, 3)); a.note(4, buf(2)); await a.flush();
const b = new PageStore(be, 'k', B, 1e6);
await b.load();
await b.wipe();
const c = new PageStore(be, 'k', B, 1e6);
console.log(JSON.stringify({ left: [...be._st.keys()], reload: (await c.load()).length }));
""",
    )
    assert out == {"left": [], "reload": 0}


@needs_node
def test_page_cache_cap_evicts_the_oldest_unused_first(tmp_path: Path) -> None:
    out = run_node(
        tmp_path,
        STORE_JS
        + """
let clock = 0;
const be = backend();
const cap = 10 * B;
const a = new PageStore(be, 'k', B, cap, () => ++clock);
await a.load();
a.note(0, buf(3)); await a.flush();       // t=1
a.note(10, buf(3)); await a.flush();      // t=2
a.note(20, buf(3)); await a.flush();      // t=3   9 blocks stored
const b = new PageStore(be, 'k', B, cap, () => ++clock);
await b.load();                           // 9 blocks <= cap: nothing evicted
b.markUsed(0); await b.flush();           // run 0 is hot again
const c = new PageStore(be, 'k', B, 6 * B, () => ++clock);
const runs = await c.load();              // cap 6 blocks: evict down to 4.5 -> keep the newest by use
console.log(JSON.stringify({ stored: [...be._st.values()].map((s) => s.start).sort((x, y) => x - y), kept: runs.map((r) => r.start).sort((x, y) => x - y),
  noOverwriteShorter: await (async () => { const d = new PageStore(be, 'k', B, 1e6, () => ++clock); await d.load();
    d.note(0, buf(1, 9)); await d.flush(); return (await be.runs('k')).find((r) => r.start === 0).buf.length / B; })() }));
""",
    )
    # at the smaller cap the two oldest unused runs (10, 20) go, the touched run 0 stays (flush's own eviction: below)
    assert out["stored"] == [0] and out["kept"] == [0]
    assert (
        out["noOverwriteShorter"] == 3
    )  # a header-only run never replaces the longer prefetch run at the same start


@needs_node
def test_page_cache_falls_back_when_storage_is_refused(tmp_path: Path) -> None:
    """No IndexedDB (or one that throws, as in some private modes): idbBackend() is null, never an exception."""
    out = run_node(
        tmp_path,
        STORE_JS
        + """
const refuse = { open() { throw new DOMException('denied', 'SecurityError'); } };
const rejects = { open() { const r = {}; queueMicrotask(() => r.onerror?.()); r.error = new Error('blocked'); return r; } };
console.log(JSON.stringify({ none: await idbBackend(undefined), throws: await idbBackend(refuse), rejects: await idbBackend(rejects) }));
""",
    )
    assert out == {"none": None, "throws": None, "rejects": None}


def test_worker_uses_the_store_only_through_guards() -> None:
    """The worker's persistent path is optional everywhere: every use is `persist?.` or inside a try."""
    src = (SITE / "worker.js").read_text()
    assert "import { PageStore, buildKey, headerMatches, idbBackend, readHeader, sameBlock, storedHeader }" in src
    assert (
        "persist?.flush()" in src
        and "persist?.note(" in src
        and "persist?.markUsed(" in src
    )
    assert (
        "if (header && !sameBlock(blocks.get(0), header)) { await store.wipe();" in src
    )  # page 0 must match the network's, when the header came from the network
    assert "buildKey(boot)" in src


# ---------------------------------------------------------------------- wait indicator (site/progress.js)
@needs_node
def test_progress_messages_are_never_replies_and_are_throttled(tmp_path: Path) -> None:
    out = run_node(
        tmp_path,
        """
import { isProgress, makeGate, Tracker } from './progress.mjs';
const gate = makeGate(125);
const sent = [0, 10, 50, 124, 125, 130, 300, 301, 600].filter((t) => gate(t));
const t = new Tracker();
t.begin(1, 'search', 0);
const reply = { id: 1, ok: true, result: {}, stats: {} };
const prog = { progress: 1, opId: 1, requests: 2, bytes: 8192, fetching: true };
console.log(JSON.stringify({
  sent, forced: [gate(601, true), gate(602, true)],
  replyIs: isProgress(reply), progIs: isProgress(prog), withId: isProgress({ ...prog, id: 1 }),
  updates: t.update(prog, 5), ignoresReply: t.update(reply, 5), unknownOp: t.update({ ...prog, opId: 9 }, 5),
  stillPending: t.active,
}));
""",
    )
    assert out["sent"] == [0, 125, 300, 600]  # at most one per 125 ms: 8 a second
    assert out["forced"] == [True, True]
    assert out["replyIs"] is False and out["progIs"] is True and out["withId"] is False
    assert (
        out["updates"] is True
        and out["ignoresReply"] is False
        and out["unknownOp"] is False
    )
    assert out["stillPending"] is True  # a progress message never resolves a call


@needs_node
def test_progress_wording_per_stage_and_the_prefetch_bar(tmp_path: Path) -> None:
    out = run_node(
        tmp_path,
        """
import { describe, fraction, STAGES } from './progress.mjs';
const o = (stage, more = {}) => describe('open', { stage, ...more });
console.log(JSON.stringify({
  stages: STAGES,
  boot: describe('boot', null), header: o('header'), store: o('store'), engine: o('engine'), open: o('open'),
  prefetch: o('prefetch', { done: 1.5e6, total: 3e6, restored: 120 }),
  prefetch1: o('prefetch', { done: 0, total: 3e6, restored: 1 }),
  prefetchUnknown: o('prefetch', { restored: 0 }),
  engineRestored: o('engine', { restored: 7 }),
  noMsg: describe('open', null),
  fr: [fraction(1, 4), fraction(9, 4), fraction(0, 0), fraction(1, undefined), fraction(-1, 4), fraction(0, 4)],
  search: describe('search', null), searchN: describe('search', { requests: 3, bytes: 12000 }),
  fetching: describe('search', { requests: 14, bytes: 310000, fetching: true }),
  fetching1: describe('record', { requests: 1, bytes: 1e6, fetching: true }),
  warm: describe('record', { requests: 2, bytes: 4096 * 6, fetching: true, done: 4096 * 3, total: 4096 * 6 }),
  ops: ['search', 'counts', 'record', 'almanac', 'sql', 'bodies', 'edges', 'cids', 'cidOf', 'nope'].map((x) => describe(x, null).text),
}));
""",
    )
    assert out["stages"] == ["boot", "header", "store", "prefetch", "engine", "open"]
    assert out["boot"]["text"] == "Reading the index description"
    assert out["header"]["text"] == "Reading the index header"
    assert (
        out["store"]["text"] == "Restoring the database pages saved by your last visit"
    )
    assert out["engine"]["text"] == "Starting the database engine"
    assert out["open"]["text"] == "Opening the index"
    assert out["prefetch"]["text"] == (
        "Fetching the shared database pages: 1.5 MB of 3.0 MB, 120 database pages restored from your last visit"
    )
    assert out["prefetch"]["fraction"] == 0.5
    assert out["prefetch1"]["text"].endswith(
        "1 database page restored from your last visit"
    )
    assert out["prefetch1"]["fraction"] == 0
    assert (
        out["prefetchUnknown"]["fraction"] is None
    )  # no total: indeterminate, no invented percentage
    assert out["engineRestored"]["text"].endswith(
        "7 database pages restored from your last visit"
    )
    assert out["noMsg"]["text"] == "Reading the index header"
    assert out["fr"] == [0.25, 1, None, None, None, 0]
    assert (
        out["search"]["text"] == "Searching the index"
        and out["search"]["fraction"] is None
    )
    assert out["searchN"]["text"] == "Searching the index: 3 requests, 12 kB so far"
    assert out["fetching"]["text"] == "Fetching database pages: 14 requests, 310 kB"
    assert (
        out["fetching"]["fraction"] is None
        and out["fetching"]["announce"] == "Fetching database pages"
    )
    assert out["fetching1"]["text"] == "Fetching database pages: 1 request, 1.0 MB"
    assert (
        out["warm"]["fraction"] == 0.5
    )  # the pages of a result list: total known up front
    assert out["ops"][2] == "Opening the record" and out["ops"][-1] == "Working"
    assert len(set(out["ops"])) == len(out["ops"])


@needs_node
def test_nothing_shows_for_a_fast_operation_and_a_stall_says_so(tmp_path: Path) -> None:
    out = run_node(
        tmp_path,
        """
import { Tracker } from './progress.mjs';
const t = new Tracker();
const at = (now) => t.view(now);
t.begin(1, 'search', 1000);
const fast = [at(1000), at(1299)];
t.update({ progress: 1, opId: 1, requests: 2, bytes: 8192, fetching: true }, 1100);
const shown = at(1300);
const quiet = at(1100 + 5999);
const stalled = at(1100 + 6000);
t.update({ progress: 1, opId: 1, requests: 3, bytes: 12288, fetching: true }, 7200);
const recovered = at(7300);
t.end(1);
const gone = at(7400);
t.begin(2, 'sql', 8000);
t.update({ progress: 1, opId: 2, requests: 0, bytes: 0, fetching: false }, 8001);
const cpu = at(8001 + 6000);
t.end(2); t.begin(3, 'record', 9000);
const silent = at(9000 + 6000);
const b = new Tracker(); b.begin(0, 'boot', 0);
console.log(JSON.stringify({ fast, shown, quiet, stalled, recovered, gone, cpu, silent, boot: b.view(6500), idle: new Tracker().view(1e9) }));
""",
    )
    assert out["fast"] == [None, None]  # an answer inside 300 ms leaves no trace
    assert out["shown"]["text"] == "Fetching database pages: 2 requests, 8 kB"
    assert not out["quiet"].get("stalled")
    assert (
        out["stalled"]["text"]
        == "Still waiting for the server\u2026 (2 requests, 8 kB so far)"
    )
    assert out["stalled"]["stalled"] is True and out["stalled"]["fraction"] is None
    assert out["recovered"]["text"].startswith(
        "Fetching database pages"
    )  # a new message clears the stall
    assert out["gone"] is None
    assert (
        out["cpu"]["text"] == "Still working\u2026"
    )  # quiet, but not in the middle of a fetch
    assert (
        out["silent"]["text"] == "Still waiting for the server\u2026"
    )  # sent, and never a word back
    assert out["boot"]["text"] == "Still waiting for the server\u2026"
    assert out["idle"] is None


def test_worker_and_page_wire_the_progress_protocol() -> None:
    """worker.js posts `progress` messages without an id, start-up stages in order, and the page routes them before replies."""
    w = (SITE / "worker.js").read_text()
    order = [
        w.index(f'stage("{s}")')
        for s in ("header", "store", "prefetch", "engine", "open")
    ]
    assert order == sorted(order)
    assert (
        "progress: 1, opId" in w and "id: cur.id" not in w
    )  # `id` is what replies are matched on
    assert "makeGate(" in w and "report(true)" in w
    a = (SITE / "app.js").read_text()
    assert a.index("isProgress(data)") < a.index("pending.get(data.id)")
    assert 'role="status"' in (SITE / "index.html").read_text()
    assert "prefers-reduced-motion" in (SITE / "style.css").read_text()
    assert "aria-live" in (SITE / "index.html").read_text()


def test_no_bare_bar_rule_in_the_stylesheet() -> None:
    """The wait indicator's `.bar` once also styled the filter histograms' `.bar` (every histogram bar swept forever,
    30 Dec): each `.bar` rule must name its container."""
    css = re.sub(r"/\*.*?\*/", "", (SITE / "style.css").read_text(), flags=re.S)
    selectors = [
        s.strip() for rule in re.findall(r"([^{}]+)\{", css) for s in rule.split(",")
    ]
    bare = [s for s in selectors if re.match(r"\.bar\b", s)]
    assert bare == []


# ---------------------------------------------------------------------- activity feed, close button, stats for nerds
@needs_node
def test_sql_shortener_collapses_whitespace_cuts_in_lists_and_caps_length(
    tmp_path: Path,
) -> None:
    out = run_node(
        tmp_path,
        """
import { shortSql } from './progress.mjs';
const ids = Array.from({ length: 50 }, (_, i) => i + 1).join(', ');
const marks = Array(20).fill('?').join(',');
const long = "SELECT a, b, c, d, e, f FROM card WHERE title LIKE '" + 'x'.repeat(400) + "'";
console.log(JSON.stringify({
  ws: shortSql("  SELECT  rid\\n   FROM\\tcard \\n WHERE rid = ?  "),
  list: shortSql(`SELECT rid, title FROM card WHERE rid IN (${ids})`),
  marks: shortSql(`SELECT rid FROM detail WHERE rid IN (${marks}) AND x = 1`),
  few: shortSql('SELECT 1 WHERE a IN (1, 2, 3)'),
  sub: shortSql('SELECT 1 WHERE a IN (SELECT b FROM t WHERE c IN (?,?,?,?,?,?))'),
  long: shortSql(long), cap20: shortSql(long, 20), again: shortSql(long) === shortSql(long),
  empty: shortSql(''), kw: ['SELECT', 'WITH', 'PRAGMA', 'INSERT'].map((k) => shortSql(`${k} ` + 'z'.repeat(500)).split(' ')[0]),
}));
""",
    )
    assert out["ws"] == "SELECT rid FROM card WHERE rid = ?"
    assert out["list"] == "SELECT rid, title FROM card WHERE rid IN (\u2026 50 ids)"
    assert (
        out["marks"] == "SELECT rid FROM detail WHERE rid IN (\u2026 20 ids) AND x = 1"
    )
    assert out["few"] == "SELECT 1 WHERE a IN (1, 2, 3)"  # a short list stays readable
    assert "IN (\u2026 6 ids)" in out["sub"] and out["sub"].startswith(
        "SELECT 1 WHERE a IN (SELECT"
    )
    assert len(out["long"]) <= 110 and out["long"].endswith("\u2026")
    assert out["long"].startswith("SELECT a, b, c")  # nothing is cut from the front
    assert len(out["cap20"]) <= 20 and out["cap20"].startswith("SELECT")
    assert out["again"] is True and out["empty"] == ""
    assert out["kw"] == ["SELECT", "WITH", "PRAGMA", "INSERT"]


@needs_node
def test_feed_keeps_the_last_lines_and_names_database_pages(tmp_path: Path) -> None:
    out = run_node(
        tmp_path,
        """
import { Feed, Tracker, lineText, FEED_LINES } from './progress.mjs';
const f = new Feed();
const evs = Array.from({ length: 20 }, (_, i) => ({ n: i + 1, k: 'sql', s: `SELECT ${i}` }));
f.add(evs);
const capped = f.lines.map((l) => l.s);
f.add([{ k: 'done', n: 20, ms: 3.2 }, { k: 'done', n: 1, ms: 9 }]);   // n=1 was pushed out: ignored
const withMs = f.lines.at(-1).ms, v1 = f.v;
f.add([{ n: 21, k: 'net', p1: 18204, p2: 18211, bytes: 32768 }, { n: 22, k: 'net', p1: 7, p2: 7, bytes: 4096 }]);
const net = f.lines.slice(-2).map(lineText);
const g = new Feed();
g.add([{ k: 'cache', saved: 40, mem: 0 }, { k: 'cache', saved: 22, mem: 12 }, { k: 'cache', saved: 0, mem: 0 }]);
const cache = g.lines.map(lineText);
g.add([{ n: 3, k: 'sql', s: 'SELECT 1' }, { k: 'cache', saved: 1, mem: 0 }]);
const t = new Tracker(); t.begin(7, 'search', 0);
t.update({ progress: 1, opId: 7, requests: 0, bytes: 0, fetching: false, feed: [{ n: 1, k: 'sql', s: 'SELECT 1' }] }, 10);
t.update({ progress: 1, opId: 99, feed: [{ n: 1, k: 'sql', s: 'ghost' }] }, 11);
const view = t.view(400);
console.log(JSON.stringify({ cap: FEED_LINES, capped, withMs, bumped: f.v > v1, net, cache, after: g.lines.map(lineText),
  viewLines: view.lines.map(lineText), unknown: [lineText({ k: '?' }), lineText({ k: 'restored', count: 67 }), lineText({ k: 'stage', name: 'prefetch' })] }));
""",
    )
    assert out["cap"] == 6 and out["capped"] == [f"SELECT {i}" for i in range(14, 20)]
    assert out["withMs"] == 3.2 and out["bumped"]
    assert out["net"] == [
        "Fetching database pages 18,204-18,211, 33 kB",
        "Fetching database page 7, 4 kB",
    ]
    # the case the user called out: a fully cached operation still shows life, merged into one line per kind
    assert out["cache"] == [
        "62 database pages from your saved copy",
        "12 database page reads from memory",
    ]
    assert out["after"][-1] == "1 database page from your saved copy"
    assert out["viewLines"] == [
        "SELECT 1"
    ]  # a message for an operation that is gone changes nothing
    assert out["unknown"] == [
        "",
        "67 database pages restored from your saved copy",
        "Fetching the shared database pages",
    ]


@needs_node
def test_close_state_logic(tmp_path: Path) -> None:
    out = run_node(
        tmp_path,
        """
import { PanelState } from './progress.mjs';
const p = new PanelState(); const view = { text: 'x' };
const a = [p.visible(view), p.visible(null)];
const esc = [p.key('a'), p.closed, p.key('Escape'), p.closed, p.key('Escape')];
const b = [p.visible(view)];
p.reopen();
console.log(JSON.stringify({ a, esc, b, c: p.visible(view) }));
""",
    )
    assert out["a"] == [True, False]
    assert out["esc"] == [
        False,
        False,
        True,
        True,
        False,
    ]  # only Escape closes; closing twice is a no-op
    assert out["b"] == [False] and out["c"] is True


@needs_node
def test_stats_log_bounds_versions_and_storage_failures(tmp_path: Path) -> None:
    out = run_node(
        tmp_path,
        """
import { StatsLog, KEY, VERSION, MAX_OPS, entry, stageRows, OP_WORDS, summary, opLine } from './statslog.mjs';
const mem = () => { const m = new Map(); return { m, getItem: (k) => m.get(k) ?? null, setItem: (k, v) => { m.set(k, v); }, removeItem: (k) => { m.delete(k); } }; };
const stats = (extra = {}) => ({ requests: 2, bytes: 16000, ms: 389.4, detail: { sql: [['SELECT 1', 0.2]], sqlN: 1, net: [[5, 8, 12.4]], netN: 1, saved: 3, mem: 9 }, ...extra });
const res = {};
// bounds: operations
let st = mem(); let log = new StatsLog(st);
for (let i = 0; i < 260; i++) log.add(entry('search', `q${i}`, stats(), 1000 + i));
res.ops = log.count(); res.newest = log.ops.at(-1).label; res.oldest = log.ops[0].label; res.maxOps = MAX_OPS;
// bounds: bytes (big statements)
const big = new StatsLog(mem(), Date.now, { maxBytes: 20000 });
for (let i = 0; i < 60; i++) big.add(entry('sql', 'x'.repeat(500), stats({ detail: { sql: Array.from({ length: 30 }, () => ['y'.repeat(300), 1]) } }), i));
res.bigBytes = big.json().length; res.bigOps = big.count(); res.bigKeepsNewest = big.ops.at(-1).t === 59;
// per-entry caps
const e = entry('sql', 'L'.repeat(500), stats({ detail: { sql: Array.from({ length: 80 }, () => ['s', 1]), sqlN: 80 } }));
res.entry = { label: e.label.length, sql: e.sql.length, sqlN: e.sqlN };
// save then a new visit reads the past
log.save(); const raw = JSON.parse(st.m.get(KEY));
res.saved = { v: raw.v, visits: raw.visits.length, version: VERSION };
const again = new StatsLog(st); res.past = again.past.length && again.past[0].ops.length; again.add(entry('record', 'cid', stats(), 5));
res.twoVisits = again.visits().length;
// versions, corruption, odd shapes
const bad = (v) => { const s = mem(); s.setItem(KEY, v); return new StatsLog(s).past.length; };
res.bad = [bad('{not json'), bad('[]'), bad('null'), bad(JSON.stringify({ v: 99, visits: [{ t: 1, ops: [{}] }] })), bad(JSON.stringify({ v: 1, visits: 'no' })), bad(JSON.stringify({ v: 1, visits: [{ t: 'x', ops: [] }, 5] })), bad('')];
// refused storage: getItem, setItem and removeItem all throw; the property itself throws
const boom = { getItem() { throw new Error('denied'); }, setItem() { throw new DOMException('quota', 'QuotaExceededError'); }, removeItem() { throw new Error('denied'); } };
const refused = new StatsLog(boom); refused.add(entry('search', 'a', stats()));
res.refused = [refused.save(), refused.count()]; refused.clear(); res.refusedClear = refused.count();
const thrower = {}; Object.defineProperty(thrower, 'x', { get() { throw new Error('no'); } });
res.noStorage = [new StatsLog(null).save(), new StatsLog(undefined).count()];
// clear removes the stored log and this visit's operations
again.save(); const had = st.m.has(KEY); again.clear();
res.clear = [had, st.m.has(KEY), again.count(), again.past.length];
// words and lines
res.summary = summary('cids', { requests: 2, bytes: 16000, ms: 389.4 }, 721000);
res.summary1 = summary('search', { requests: 1, bytes: 4096, ms: 5 }, 4096);
res.words = Object.keys(OP_WORDS);
res.line = opLine(entry('search', 'terras', stats(), 1));
res.stages = stageRows(180, { header: 90, store: 120, prefetch: 400, wasm: 900, db: 960, storedBlocks: 67, persistent: true }, 557000);
res.stages2 = stageRows(null, { header: 90, store: 120, prefetch: 120, wasm: 500, db: 520, persistent: false }, 0);
console.log(JSON.stringify(res));
""",
    )
    assert out["ops"] == 200 == out["maxOps"]
    assert out["newest"] == "q259" and out["oldest"] == "q60"  # the oldest go first
    assert out["bigBytes"] <= 20000 and out["bigOps"] >= 1 and out["bigKeepsNewest"]
    assert out["entry"] == {"label": 80, "sql": 25, "sqlN": 80}
    assert out["saved"] == {"v": 1, "visits": 1, "version": 1}
    assert out["past"] == 200 and out["twoVisits"] == 2
    assert out["bad"] == [
        0,
        0,
        0,
        0,
        0,
        0,
        0,
    ]  # corrupt, another version, wrong shape: shown as empty, never an error
    assert out["refused"] == [False, 1] and out["refusedClear"] == 0
    assert out["noStorage"] == [False, 0]
    assert out["clear"] == [True, False, 0, 0]
    assert (
        out["summary"]
        == "Last: looking up link addresses, 2 requests, 16 kB, 389 ms. Session: 721 kB."
    )
    assert out["summary1"].startswith("Last: searching, 1 request, ")
    assert "cids" not in out["summary"]
    assert out["line"].startswith(
        "searching \u201cterras\u201d: 389 ms, 2 requests, 16 kB, 3 database pages"
    )
    assert [r["ms"] for r in out["stages"]] == [180, 90, 30, 280, 500, 60]
    assert out["stages"][2]["note"] == "67 database pages"
    assert out["stages"][3]["note"] == "557 kB"
    assert out["stages2"][0]["ms"] is None
    assert out["stages2"][2]["note"] == "no saved copy in this browser"
    assert out["stages2"][3]["note"] == "nothing to fetch"


def test_every_worker_op_has_plain_words() -> None:
    w = (SITE / "worker.js").read_text()
    ops = re.search(r"const OPS = \{([^}]*)\}", w)
    assert ops
    names = {m.split(":")[0].strip() for m in ops[1].split(",") if m.strip()}
    assert {"search", "record", "cids", "sql", "open"} <= names
    words = (SITE / "statslog.js").read_text()
    block = re.search(r"export const OP_WORDS = \{(.*?)\n\};", words, re.S)
    assert block
    have = set(re.findall(r"(\w+): \"", block[1]))
    assert names <= have, f"ops without plain words: {names - have}"
    # progress.js names the same operations for the headline
    prog = (SITE / "progress.js").read_text()
    for op in names - {"open", "searchSql"}:
        assert re.search(rf"\b{op}: \"", prog), op


def test_wording_says_database_pages() -> None:
    """The visitor-facing strings of the indicator, feed and stats never say bare 'pages of the index' / 'index pages'."""
    for name in ("progress.js", "statslog.js", "app.js", "worker.js", "index.html"):
        text = (SITE / name).read_text()
        for bad in (
            "pages of the index",
            "index pages",
            "shared pages",
            "Fetching pages",
            "Restoring pages",
        ):
            assert bad not in text, f"{name}: {bad!r}"
    assert "database pages" in (SITE / "progress.js").read_text()


def test_new_classes_are_prefixed_and_the_stylesheet_has_no_bare_bar() -> None:
    css = (SITE / "style.css").read_text()
    html = (SITE / "index.html").read_text() + (SITE / "app.js").read_text()
    # no rule styles a bare .bar / .feed / .log / .say / .t / .ms / .x: the first wait indicator's `.bar` restyled the histograms
    selectors = re.findall(r"([^{}]+)\{", re.sub(r"/\*.*?\*/", "", css, flags=re.S))
    generic = {
        "bar",
        "feed",
        "log",
        "say",
        "t",
        "ms",
        "x",
        "op",
        "sql",
        "net",
        "time",
        "table",
        "actions",
    }
    for sel in selectors:
        for part in sel.split(","):
            first = re.match(r"\s*\.([\w-]+)", part)
            if first and not part.lstrip().startswith("@"):
                assert first[1] not in generic, f"bare .{first[1]} rule: {part.strip()}"
    # everything the indicator and the stats section add starts with prog- or nerd- and is scoped under .prog / .nerd
    for cls in set(re.findall(r"\.((?:prog|nerd)-[\w-]+)", css)):
        for sel in selectors:
            for part in sel.split(","):
                if f".{cls}" in part and not part.strip().startswith("@"):
                    assert re.match(r"\s*\.(prog|nerd)\b", part), (
                        f".{cls} is not scoped: {part.strip()}"
                    )
    used = set(re.findall(r'class[=:] ?"([\w -]+)"', html))
    mine = {c for u in used for c in u.split() if c.startswith(("prog-", "nerd-"))}
    assert {
        "prog-x",
        "prog-feed",
        "prog-bar",
        "prog-say",
        "nerd-body",
        "nerd-hint",
    } <= mine
    others = (SITE / "style.css").read_text()
    for c in mine:  # every prog-/nerd- class in the page has a rule or is a pure hook
        assert c in others or c in ("nerd-net", "nerd-msg", "nerd-empty")


def test_page_wires_the_close_button_stats_and_text_only_feed() -> None:
    a = (SITE / "app.js").read_text()
    h = (SITE / "index.html").read_text()
    assert re.search(
        r'<button type="button" id="progx"[^>]*aria-label=', h
    )  # a real, labelled button
    assert 'id="progsr"' in h and 'role="status"' in h
    assert "panelState.key(e.key)" in a  # Escape inside the panel
    assert a.index("spoken.textContent = v.announce") < a.index(
        "if (panel.hidden) return"
    )  # status survives a closed panel
    assert "innerHTML" not in a and "insertAdjacentHTML" not in a
    assert "nerd.clear()" in a and "navigator.clipboard.writeText" in a
    assert 'id="nerd"' in h and 'id="nerdshow"' in h
    assert "Kept only in this browser" in a
    # the panel's own animation is switched off under prefers-reduced-motion
    css = (SITE / "style.css").read_text()
    assert "prefers-reduced-motion: reduce" in css and "prog-sweep" in css


def test_worker_feeds_the_log_without_touching_replies() -> None:
    w = (SITE / "worker.js").read_text()
    assert "shortSql(" in w and "feedEv(" in w and "detail:" in w
    assert (
        'k: "cache"' in w and "saved.delete(i)" in w
    )  # cached reads are counted, split saved copy / memory
    assert 'k: "net"' in w and 'k: "restored"' in w
    assert "id: cur.id" not in w


# ---------------------------------------------------------------------- Explain (EXPLAIN QUERY PLAN in stats for nerds)
@needs_node
def test_plan_tree_indents_by_parent_and_flags_costly_lines(tmp_path: Path) -> None:
    out = run_node(
        tmp_path,
        """
import { planTree, planWarning, TIPS, PLAN_LINES, StatsLog, entry } from './statslog.mjs';
const rows = [
  { id: 2, parent: 0, detail: 'SEARCH card USING INTEGER PRIMARY KEY (rowid=?)' },
  { id: 5, parent: 2, detail: 'SCAN detail' },
  { id: 6, parent: 5, detail: 'SEARCH x USING INDEX ix (a=?)' },
  { id: 9, parent: 0, detail: 'USE TEMP B-TREE FOR ORDER BY' },
];
const many = Array.from({ length: 40 }, (_, i) => ({ id: i + 1, parent: 0, detail: 'SEARCH t' + 'x'.repeat(300) }));
const warn = (d) => planWarning(d)?.kind ?? null;
const mem = () => { const m = new Map(); return { getItem: (k) => m.get(k) ?? null, setItem: (k, v) => { m.set(k, v); }, removeItem: (k) => { m.delete(k); } }; };
const log = new StatsLog(mem());
const e = entry('search', 'q', { requests: 0, bytes: 0, ms: 1, detail: { sql: [['SELECT 1', 1, 'SELECT 1 WHERE a = ?', [7]]], sqlN: 1 } }, 1);
e.sql[0][2] = [[0, 'SCAN card USING COVERING INDEX i']];
log.add(e);
console.log(JSON.stringify({
  tree: planTree(rows), empty: planTree(null), capped: [planTree(many).length, planTree(many)[0][1].length, PLAN_LINES],
  warn: {
    scan: warn('SCAN card'), scanTable: warn('SCAN detail'),
    covering: warn('SCAN card USING COVERING INDEX idx_card_adate'), usingIndex: warn('SCAN card USING INDEX idx_card_cls'),
    pk: warn('SEARCH card USING INTEGER PRIMARY KEY (rowid=?)'), search: warn('SEARCH ids USING INDEX sqlite_autoindex_ids_1 (value=?)'),
    fts: warn('SCAN fts VIRTUAL TABLE INDEX 0:M1'), constant: warn('SCAN CONSTANT ROW'), constants: warn('SCAN 3 CONSTANT ROWS'),
    temp: warn('USE TEMP B-TREE FOR ORDER BY'), tempGroup: warn('USE TEMP B-TREE FOR GROUP BY'),
  },
  tips: TIPS, tipScan: planWarning('SCAN card').tip,
  full: e.x, stored: JSON.parse(log.json()).visits[0].ops[0],
}));
""",
    )
    assert out["tree"] == [
        [0, "SEARCH card USING INTEGER PRIMARY KEY (rowid=?)"],
        [1, "SCAN detail"],
        [2, "SEARCH x USING INDEX ix (a=?)"],
        [0, "USE TEMP B-TREE FOR ORDER BY"],
    ]
    assert out["empty"] == [] and out["capped"] == [12, 160, 12]
    w = out["warn"]
    assert w["scan"] == w["scanTable"] == "scan"
    assert w["temp"] == w["tempGroup"] == "temp"
    for quiet in (
        "covering",
        "usingIndex",
        "pk",
        "search",
        "fts",
        "constant",
        "constants",
    ):
        assert w[quiet] is None, (
            quiet
        )  # covering-index scans and key lookups are shown plainly
    assert (
        out["tipScan"]
        == "reads the whole table: every database page of it may be fetched"
    )
    # the full statement and its bound values stay in memory for Explain; the stored/copied log keeps only the short text + plan
    assert out["full"] == [["SELECT 1 WHERE a = ?", [7]]]
    assert "x" not in out["stored"] and out["stored"]["sql"][0][2] == [
        [0, "SCAN card USING COVERING INDEX i"]
    ]


@needs_node
def test_explain_reply_is_matched_by_id_not_by_an_operation(tmp_path: Path) -> None:
    out = run_node(
        tmp_path,
        """
import { Tracker, isProgress } from './progress.mjs';
const t = new Tracker();
t.begin(1, 'search', 0); t.begin(2, 'explain', 5);
const a = t.update({ progress: 1, opId: 2, requests: 0, bytes: 0, fetching: false }, 10);
const b = t.update({ progress: 1, opId: 1, requests: 3, bytes: 9000, fetching: true }, 11);
const view = t.view(400);               // the oldest operation (the search) is what the panel talks about
t.end(2);
console.log(JSON.stringify({ a, b, text: view.text, left: t.ops.size, reply: isProgress({ id: 2, ok: true }) }));
""",
    )
    assert out["a"] and out["b"] and out["left"] == 1 and out["reply"] is False
    assert out["text"] == "Fetching database pages: 3 requests, 9.0 kB".replace(
        "9.0 kB", "9 kB"
    )


def test_worker_explain_is_read_only_unlogged_and_the_page_skips_it() -> None:
    w = (SITE / "worker.js").read_text()
    body = w[w.index("function explain(") : w.index("const OPS =")]
    assert (
        "EXPLAIN QUERY PLAN" in body and "rows(" not in body
    )  # not through the logged path
    assert "select|with" in body  # only SELECT statements are explained
    assert "explain" in re.search(r"const OPS = \{([^}]*)\}", w)[1]
    a = (SITE / "app.js").read_text()
    assert (
        "if (!QUIET.has(p.op))" in a
        and 'const QUIET = new Set(["explain", "analyze", "bytecode"])' in a
    )  # not summed up, not logged as an operation
    assert (
        'call("explain"' in a and "autoExplain(newest)" in a and "plans.get(key)" in a
    )
    assert "nerd-explain" in a and "innerHTML" not in a
    css = (SITE / "style.css").read_text()
    assert ".nerd .nerd-warn" in css and "var(--flag)" in css


def test_stats_body_never_passes_null_to_replace_children() -> None:
    """replaceChildren(null) writes the text "null" (it showed under the buttons): optional nodes are spread from arrays."""
    a = (SITE / "app.js").read_text()
    body = a[
        a.index("function nerdRender()") : a.index('nerdEl.addEventListener("toggle"')
    ]
    assert '...(past.length ? [el("h3", {}, "Earlier visits")] : [])' in body
    assert re.search(r"[(,]\s*null\s*[,)]", body.replace("data(true), null, 1", "")) is None


# ---------------------------------------------------------------------- plan box, FTS gloss, Analyze (31 Dec)
@needs_node
def test_fts_gloss_tooltips_and_plan_button_states(tmp_path: Path) -> None:
    out = run_node(
        tmp_path,
        """
import { ftsGloss, planWarning, planButton, analyzeButton, TIPS } from './statslog.mjs';
console.log(JSON.stringify({
  user: ftsGloss('SCAN fts VIRTUAL TABLE INDEX 0:M4><'),
  rank: ftsGloss('SCAN fts VIRTUAL TABLE INDEX 32:M4r'),
  desc: ftsGloss('SCAN fts VIRTUAL TABLE INDEX 192:M4'),
  eq: ftsGloss('SCAN fts VIRTUAL TABLE INDEX 0:='),
  otherTable: ftsGloss('SCAN pragma_table_info VIRTUAL TABLE INDEX 0:M4'),
  unknownItem: ftsGloss('SCAN fts VIRTUAL TABLE INDEX 0:Z9'),
  notVirtual: ftsGloss('SCAN card'),
  customName: ftsGloss('SCAN body VIRTUAL TABLE INDEX 0:M1', ['body']),
  scan: planWarning('SCAN detail'), temp: planWarning('USE TEMP B-TREE FOR ORDER BY'), tips: TIPS,
  planNone: planButton({ hasPlan: false, shown: false }), planShown: planButton({ hasPlan: true, shown: true }),
  planHidden: planButton({ hasPlan: true, shown: false }), planPast: planButton({ hasPlan: false, shown: false, kept: false }),
  planBusy: planButton({ hasPlan: false, shown: false, busy: true }),
  an0: analyzeButton({ hasResult: false, shown: false }), anShown: analyzeButton({ hasResult: true, shown: true }),
  anHidden: analyzeButton({ hasResult: true, shown: false }), anBlock: analyzeButton({ hasResult: false, shown: false, block: 'only SELECT' }),
  anPast: analyzeButton({ hasResult: true, shown: true, block: 'earlier visit' }), anBusy: analyzeButton({ hasResult: false, shown: false, busy: true }),
}));
""",
    )
    assert (
        out["user"]
        == "full-text index lookup: MATCH, rowid lower bound, rowid upper bound"
    )
    assert out["rank"].endswith("MATCH, rank, ordered by rank")
    assert out["desc"].endswith("ordered by rank (descending)") or out["desc"].endswith(
        "(descending)"
    )
    assert "rowid equals" in out["eq"]
    for none in ("otherTable", "unknownItem", "notVirtual"):
        assert out[none] is None, none
    assert out["customName"].startswith("full-text index lookup")
    # tooltips are true per kind: a temp B-tree sorts what it found (no database pages), a full SCAN may fetch every page
    assert out["scan"]["tip"].startswith("reads the whole table")
    assert "costs time, not database pages" in out["temp"]["tip"]
    assert "whole table" not in out["temp"]["tip"]
    assert out["planNone"]["label"] == "Show plan" and not out["planNone"]["disabled"]
    assert out["planShown"]["label"] == "Hide plan"
    assert out["planHidden"]["label"] == "Show plan"
    assert out["planPast"]["disabled"] and "this visit" in out["planPast"]["tip"]
    assert out["planBusy"]["disabled"]
    # Analyze says it runs the query, and never offers itself while blocked, but a kept result can still be toggled
    assert (
        out["an0"]["label"] == "Analyze (runs the query)"
        and "download database pages" in out["an0"]["tip"]
    )
    assert out["anShown"]["label"] == "Hide analysis"
    assert out["anHidden"]["label"] == "Show analysis"
    assert out["anBlock"]["disabled"] and "only SELECT" in out["anBlock"]["tip"]
    assert not out["anPast"]["disabled"] and out["anPast"]["label"] == "Hide analysis"
    assert out["anBusy"]["disabled"]


@needs_node
def test_analyze_page_ranges_b_tree_map_and_sources(tmp_path: Path) -> None:
    out = run_node(
        tmp_path,
        """
import { normMap, treeOf, pageRuns, byTree, bySource, coldPages, analyzeBlock, summaryLine, digest, rangeText, counterRows, keptSummary } from './analyze.mjs';
const map = normMap([['sqlite_schema', 1, 1], ['card', 3, 100], ['fts_data', 200, 50]]);
const pages = [[1, 'b'], [3, 'b'], [21, 'n'], [22, 'n'], [23, 'e'], [24, 'e'], [150, 's'], [199, 'b'], [200, 'b'], [201, 'n']];
const r = { rows: 58, columns: 3, truncated: false, stopped: null, ms: { prepare: 0.2, first: 1, all: 3.9 }, counters: { sort: 1, fullscan: 0 },
  pages, reqs: [[21, 22, 16384, 5]], pageSize: 8192, scanstatus: false };
const d = digest(r, map);
console.log(JSON.stringify({
  badMaps: [normMap(null), normMap([]), normMap([['x', 0, 1]]), normMap([['x', 1.5, 1]]), normMap([[1, 1, 1]])].map((m) => m === null),
  tree: [1, 2, 3, 102, 103, 199, 200, 249, 250, 300].map((p) => treeOf(map, p)), noMap: treeOf(null, 5),
  unsortedMap: treeOf(normMap([['b', 50, 5], ['a', 1, 5]]), 3),
  runs: pageRuns(pages, map).map((x) => [rangeText(x), x.src, x.tree]),
  runsNoMap: pageRuns([[5, 'n'], [6, 'n'], [8, 'n']]).map(rangeText), empty: pageRuns([]), 
  trees: byTree(pages, map), unknown: byTree([[999, 'n']], map), src: bySource(pages), cold: coldPages(pages),
  blocks: [analyzeBlock('SELECT 1', true), analyzeBlock('  with x as (select 1) select * from x', true), analyzeBlock('DELETE FROM t', true), analyzeBlock('SELECT 1', false), analyzeBlock(null, true)],
  summary: d.summary, kept: keptSummary(d), runsN: d.runsN, mapped: d.mapped, dCold: d.cold,
  noMapDigest: digest(r, null).trees.map((t) => t.tree), counters: counterRows({ sort: 1 }).slice(0, 2),
  stopped: summaryLine({ ...d, stopped: 'too big', counters: { fullscan: 1200 } }),
}));
""",
    )
    assert out["badMaps"] == [True] * 5
    assert out["tree"] == [
        "sqlite_schema",
        None,
        "card",
        "card",
        None,
        None,
        "fts_data",
        "fts_data",
        None,
        None,
    ]
    assert out["noMap"] is None and out["unsortedMap"] == "a"
    assert out["runs"] == [
        ["1", "b", "sqlite_schema"],
        ["3", "b", "card"],
        ["21\u201322", "n", "card"],
        ["23\u201324", "e", "card"],
        ["150", "s", None],
        ["199", "b", None],
        ["200", "b", "fts_data"],
        ["201", "n", "fts_data"],
    ]
    assert out["runsNoMap"] == ["5\u20136", "8"] and out["empty"] == []
    assert out["trees"][0]["tree"] == "card" and out["trees"][0]["pages"] == 5
    assert out["trees"][0]["by"] == {"b": 1, "n": 2, "e": 2}
    unknown = [t for t in out["trees"] if t["tree"] == "unknown"]
    assert unknown and unknown[0]["by"] == {"s": 1, "b": 1}  # pages the map does not cover
    assert out["unknown"][0]["tree"] == "unknown"
    assert out["src"] == {"n": 3, "b": 4, "e": 2, "s": 1}
    assert out["cold"] == 6 and out["dCold"] == 6  # everything but the start-up fetch
    assert out["blocks"][0] is None and out["blocks"][1] is None
    assert "SELECT" in out["blocks"][2] and "this visit" in out["blocks"][3]
    assert "this visit" in out["blocks"][4]
    assert (
        out["summary"]
        == "58 rows \u00b7 3.9 ms \u00b7 10 database pages: 3 fetched now (16 kB, 1 request), 7 already in memory \u00b7 1 sort"
    )
    assert out["kept"] == out["summary"] and out["mapped"] is True
    assert out["noMapDigest"] == ["unknown"]
    assert out["counters"][1][:2] == ["Sorts", "1"]
    assert out["stopped"].endswith("1,200 full-scan steps \u00b7 stopped: too big")


@needs_node
def test_analyze_results_are_copied_but_never_stored(tmp_path: Path) -> None:
    out = run_node(
        tmp_path,
        """
import { StatsLog, entry } from './statslog.mjs';
const mem = () => { const m = new Map(); return { getItem: (k) => m.get(k) ?? null, setItem: (k, v) => { m.set(k, v); }, removeItem: (k) => { m.delete(k); } }; };
const log = new StatsLog(mem());
const e = entry('search', 'q', { requests: 0, bytes: 0, ms: 1, detail: { sql: [['SELECT 1', 1, 'SELECT 1', []]], sqlN: 1 } }, 1);
e.an = [{ summary: '1 row', runs: [] }];
e.sql[0][3] = '1 row';
log.add(e);
const stored = JSON.parse(log.json()).visits[0].ops[0];
const copied = log.data(true).visits[0].ops[0];
console.log(JSON.stringify({ stored, copied }));
""",
    )
    assert "an" not in out["stored"] and "x" not in out["stored"]
    assert out["stored"]["sql"][0][3] == "1 row"  # the bounded summary line is kept
    assert out["copied"]["an"] == [{"summary": "1 row", "runs": []}]
    assert "x" not in out["copied"]


def test_worker_records_pages_only_during_analyze_and_never_logs_it() -> None:
    w = (SITE / "worker.js").read_text()
    a = (SITE / "app.js").read_text()
    # recording is a single null test on the read path, set for one analyze run and always cleared
    assert w.count("let rec = null;") == 1
    assert "if (rec && !rec.pages.has(i))" in w and "rec?.pages.set(i," in w
    body = w[w.index("function analyze(") : w.index("const OPS =")]
    assert "rec = { pages: new Map()" in body and "finally {" in body
    assert body.index("rec = null") > body.index("finally {")
    assert "SQLITE_STMTSTATUS_" in body or "FULLSCAN_STEP" in body
    assert "select|with" in body and "PRAGMA shrink_memory" in body
    assert "feedEv(" not in body and "sqlDone(" not in body and "rows(" not in body
    ops = re.search(r"const OPS = \{([^}]*)\}", w)[1]
    assert "analyze" in ops and "bytecode" in ops
    # a block fetched during the run counts as "fetched now" even when a later read of it hits the cache
    assert "rec?.now.add(" in w and 'rec.now.has(i) ? "n"' in w
    # origin of every cached block: start-up fetch, later fetch, saved copy
    assert 'origin.set(i, "s")' in w and 'cur?.op === "open" ? "b" : "e"' in w
    # the page never runs Analyze by itself: only a click handler or the Run again button calls it
    calls = re.findall(r"analyzeOne\(", a)
    assert len(calls) == 3  # the definition, anClick, the Run again button: nothing automatic
    auto = a[a.index("async function autoExplain") : a.index("function scheduleSave")]
    assert "analyze" not in auto.lower()
    assert 'call("analyze"' in a and "innerHTML" not in a


def test_build_publishes_btrees_as_an_optional_bootstrap_key() -> None:
    src = (SITE.parent / "principia" / "webindex.py").read_text()
    assert 'boot["btrees"] = btrees' in src and "def btree_runs(" in src
    # the page reads it only through normMap (a missing or malformed key means "unknown table or index")
    a = (SITE / "app.js").read_text()
    assert "normMap(boot?.btrees)" in a


# ---------------------------------------------------------------------- warm start (site/boot.js, worker.js open)
BOOT_A = {"version": "v1", "sha256": "aa", "bytes": 100, "classes": [{"key": "x"}]}
BOOT_B = {"version": "v2", "sha256": "bb", "bytes": 200, "classes": [{"key": "x"}]}


def boot_flow(tmp_path: Path, body: str) -> Any:
    """Run `body` with helpers: a Map-backed storage, a fetchBoot that counts calls, an open that records and may fail."""
    pre = """
import { openIndex, readSaved, readNext, writeSaved, sameBuild, BOOT_KEY } from './boot.mjs';
const A = %s, B = %s, URL0 = 'http://h/bootstrap.json';
const mem = (init = {}) => { const m = new Map(Object.entries(init)); return { m, getItem: (k) => m.get(k) ?? null, setItem: (k, v) => { m.set(k, v); } }; };
const saved = (b) => ({ [BOOT_KEY + URL0]: JSON.stringify({ v: 1, boot: b }) });
const never = new Promise(() => {});
const later = (ms) => new Promise((r) => setTimeout(r, ms));
""" % (json.dumps(BOOT_A), json.dumps(BOOT_B))
    return run_node(tmp_path, pre + body)


@needs_node
def test_warm_start_opens_the_saved_build_with_no_network_before_ready(
    tmp_path: Path,
) -> None:
    out = boot_flow(
        tmp_path,
        """
const storage = mem(saved(A)); let nets = 0, opened = [];
// the network never answers: the saved copy alone must get the index open
const { first, ready } = openIndex({ storage, url: URL0, fetchBoot: () => { nets++; return never; }, open: async (b) => { opened.push(b.version); return 'info'; } });
const f = await first, r = await ready;
console.log(JSON.stringify({ from: f.from, version: f.boot.version, ready: r.info, from2: r.from, opened, nets, retried: !!r.retried }));
""",
    )
    # the check starts at once (one background request) but ready never waits for it
    assert out == {
        "from": "saved",
        "version": "v1",
        "ready": "info",
        "from2": "saved",
        "opened": ["v1"],
        "nets": 1,
        "retried": False,
    }


@needs_node
def test_a_newer_build_in_the_background_shows_the_notice_not_a_reopen(
    tmp_path: Path,
) -> None:
    out = boot_flow(
        tmp_path,
        """
const storage = mem(saved(A)); const log = [], opened = [];
const mk = (net, st = storage) => openIndex({ storage: st, url: URL0, fetchBoot: async () => { await later(5); return net; }, open: async (b) => { opened.push(b.version); return 1; },
  onNewer: (b) => log.push('newer ' + b.version), onChecked: (h) => log.push(h) });
const one = mk(B); await one.ready; await later(30);
const kept = readNext(storage, URL0).version;    // the next load tries the new build first
const good = readSaved(storage, URL0).version;   // the known-good copy stays until it has opened
const st2 = mem(saved(A)); const two = mk(A, st2); await two.ready; await later(30);
const down = openIndex({ storage: mem(saved(A)), url: URL0, fetchBoot: async () => { throw new Error('offline'); }, open: async () => 1, onNewer: () => log.push('WRONG'), onChecked: (h) => log.push(h) });
await down.ready; await later(30);
console.log(JSON.stringify({ log, opened, kept, good }));
""",
    )
    assert sorted(out["log"]) == ["failed", "newer", "newer v2", "same"]
    assert out["opened"] == ["v1", "v1"]  # the old build opened both times; v2 waits for the next load
    assert out["kept"] == "v2" and out["good"] == "v1"


@needs_node
def test_a_saved_bootstrap_that_cannot_open_falls_back_to_the_network_one(
    tmp_path: Path,
) -> None:
    out = boot_flow(
        tmp_path,
        """
const storage = mem(saved(A)); const opened = [], notes = [];
const fl = openIndex({ storage, url: URL0, fetchBoot: async () => { await later(5); return B; },
  open: async (b) => { opened.push(b.version); if (b.version === 'v1') throw new Error('stale-bootstrap'); return 'ok'; }, onNewer: (b) => notes.push(b.version) });
const r = await fl.ready; await later(30);
// the same build failing again is the same failure, not a loop
let err = null;
const same = openIndex({ storage: mem(saved(A)), url: URL0, fetchBoot: async () => A, open: async () => { throw new Error('boom'); } });
try { await same.ready; } catch (e) { err = e.message; }
console.log(JSON.stringify({ version: r.boot.version, from: r.from, retried: r.retried, opened, notes, err, kept: readSaved(storage, URL0).version }));
""",
    )
    assert out["version"] == "v2" and out["from"] == "network" and out["retried"]
    assert out["opened"] == ["v1", "v2"]
    assert out["notes"] == []  # the page moved to the new build itself: no notice
    assert out["err"] == "boom" and out["kept"] == "v2"


@needs_node
def test_a_fresh_visit_waits_for_the_network_and_saves_the_copy(
    tmp_path: Path,
) -> None:
    out = boot_flow(
        tmp_path,
        """
const storage = mem(); let nets = 0; const order = [], opened = [];
const fl = openIndex({ storage, url: URL0, fetchBoot: async () => { nets++; order.push('fetch'); await later(10); return A; }, open: async (b) => { order.push('open'); opened.push(b.version); return 'i'; } });
const f = await fl.first; order.push('first'); const r = await fl.ready;
// stale-bootstrap on a network copy is retried with a new fetch, as before
let tries = 0; const fl2 = openIndex({ storage: mem(), url: URL0, fetchBoot: async () => (nets++, tries++ ? B : A), open: async (b) => { if (b.version === 'v1') throw new Error('stale-bootstrap'); return 'x'; } });
const r2 = await fl2.ready;
// another failure on a network copy is not retried
let err = null; try { await openIndex({ storage: mem(), url: URL0, fetchBoot: async () => A, open: async () => { throw new Error('nope'); } }).ready; } catch (e) { err = e.message; }
// corrupt saved copies and refused storage are a fresh visit
const bad = ['{', 'null', JSON.stringify({ v: 9, boot: A }), JSON.stringify({ v: 1, boot: { version: 'x' } })].map((v) => readSaved(mem({ [BOOT_KEY + URL0]: v }), URL0));
const refuse = { getItem() { throw new Error('denied'); }, setItem() { throw new DOMException('quota'); } };
console.log(JSON.stringify({ from: f.from, order, saved: readSaved(storage, URL0).sha256, r: r.info, r2: r2.boot.version, err, bad, w: writeSaved(refuse, URL0, A), rd: readSaved(refuse, URL0), same: [sameBuild(A, A), sameBuild(A, B), sameBuild({ version: 'v', bytes: 1 }, { version: 'v', bytes: 1 })] }));
""",
    )
    assert out["from"] == "network" and out["order"][0] == "fetch"
    assert out["order"].index("fetch") < out["order"].index("open")
    assert out["saved"] == "aa" and out["r"] == "i" and out["r2"] == "v2"
    assert out["err"] == "nope"
    assert out["bad"] == [None, None, None, None]
    assert out["w"] is False and out["rd"] is None
    assert out["same"] == [True, False, True]


@needs_node
def test_header_comes_from_the_store_only_when_it_is_a_real_page_zero(
    tmp_path: Path,
) -> None:
    out = run_node(
        tmp_path,
        """
import { storedHeader } from './pagestore.mjs';
const page = (n = 4096, magic = 'SQLite format 3\0') => { const b = new Uint8Array(n); b.set(new TextEncoder().encode(magic)); return b; };
const run = (start, buf) => ({ start, buf });
const h = storedHeader([run(5, page()), run(0, page(8192))], 4096);
const copy = h && h !== undefined ? h.buffer.byteLength : null;
console.log(JSON.stringify({ ok: h?.length, copy, none: storedHeader([], 4096), later: storedHeader([run(1, page())], 4096),
  short: storedHeader([run(0, page(100))], 4096), junk: storedHeader([run(0, page(4096, 'not sqlite'))], 4096) }));
""",
    )
    assert out == {"ok": 4096, "copy": 4096, "none": None, "later": None, "short": None, "junk": None}


@needs_node
def test_stage_rows_say_where_the_description_and_header_came_from(
    tmp_path: Path,
) -> None:
    out = run_node(
        tmp_path,
        """
import { stageRows } from './statslog.mjs';
const t = { header: 5, store: 20, prefetch: 20, wasm: 25, db: 30, persistent: true, storedBlocks: 80, headerFrom: 'store', engineMs: 2300 };
console.log(JSON.stringify({ warm: stageRows(1, t, 0, 'saved copy, checked in background'), cold: stageRows(500, { header: 400, store: 410, prefetch: 410, wasm: 900, db: 910, headerFrom: 'network' }, 0) }));
""",
    )
    warm = {r["name"]: r.get("note") for r in out["warm"]}
    assert warm["Index description (bootstrap)"] == "saved copy, checked in background"
    assert warm["Index header"] == "from your saved copy"
    assert "2300 ms" in warm["Start the engine"]
    cold = {r["name"]: r.get("note") for r in out["cold"]}
    assert cold["Index description (bootstrap)"] is None and cold["Index header"] is None


def test_page_and_worker_wire_the_warm_start() -> None:
    app = (SITE / "app.js").read_text()
    worker = (SITE / "worker.js").read_text()
    assert 'from "./boot.js"' in app and "openIndex(" in app
    assert "boot = await load()" not in app  # nothing waits on the network before a saved copy opens
    assert "A newer index is available" in app and "location.reload()" in app
    # the engine starts at worker creation (module level), not inside open()
    assert re.search(r"^let engine = startEngine\(\);", worker, re.M)
    assert "sqlite3InitModule(" in worker.split("async function open")[0]
    assert "sqlite3InitModule(" not in worker.split("async function open")[1].split("\nlet roots")[0]
    # the network header is fetched only when the store has none
    assert re.search(r"else await fetchAsync\(0, 1\);", worker)
    assert worker.count("fetchAsync(0, 1)") == 1


@needs_node
def test_fold_same_repo_same_title_files(tmp_path: Path) -> None:
    """#591: the '3x+5' search listed one report twice (REPORT_EN.pdf and REPORT_JP.pdf of
    oceans20737/collatz_jacobsthal_3j5, same title): one hit with 'also: REPORT_JP.pdf'."""
    out = run_node(
        tmp_path,
        """
import { foldCopies, fileOf, repoOf } from './query.mjs';
const gh = (f) => `https://github.com/oceans20737/collatz_jacobsthal_3j5/blob/main/${f}`;
const hits = [
  { rid: 1, title: 'Jacobsthal 3j+5 report', url: gh('REPORT_EN.pdf'), kind: 'work', subkind: 'preprint', source: 'github' },
  { rid: 2, title: 'Jacobsthal 3J+5 Report', url: gh('REPORT_JP.pdf'), kind: 'work', subkind: 'preprint', source: 'github' },
  { rid: 3, title: 'Jacobsthal 3j+5 report', url: 'https://github.com/other/repo/blob/main/r.pdf', kind: 'work', source: 'github' },
  { rid: 4, title: 'lemma_a', url: gh('A.lean'), kind: 'formal', source: 'github' },
  { rid: 5, title: 'lemma_a', url: gh('B.lean'), kind: 'formal', source: 'github' },
  { rid: 6, title: 'Same page', url: 'https://x.org/a', subkind: 'webpage', source: 'web' },
  { rid: 7, title: 'Same page', url: 'https://x.org/b', subkind: 'webpage', source: 'web' },
  { rid: 8, title: 'A paper', url: 'https://doi.org/1', kind: 'work', source: 'corpus' },
  { rid: 9, title: 'A paper', url: 'https://doi.org/2', kind: 'work', source: 'corpus' },
];
const f = foldCopies(hits);
console.log(JSON.stringify({ rids: f.map((h) => h.rid), copies: f.map((h) => h.copies.map((c) => c.rid)),
  file: fileOf(gh('REPORT_JP.pdf')), repo: repoOf(gh('x')) }));
""",
    )
    assert out["rids"] == [1, 3, 4, 5, 6, 8, 9]
    assert out["copies"] == [[2], [], [], [], [7], [], []]
    assert (
        out["file"] == "REPORT_JP.pdf"
        and out["repo"] == "oceans20737/collatz_jacobsthal_3j5"
    )


def test_page_and_cli_share_the_fold() -> None:
    """The page and `./p farmhand search` (the eval's web scope) fold with the same query.js function."""
    app = (SITE / "app.js").read_text()
    cli = (SITE.parent / "tools" / "farmhand_search.mjs").read_text()
    assert "function foldCopies" not in app and "foldCopies(res.hits)" in app
    assert "foldCopies(" in cli


# ---------------------------------------------------------------------- Sonata's findings of 31 Dec (deployed copy 6044dace)
def run_worker(tmp_path: Path, body: str) -> Any:
    """Run `body` against the real worker.js under node: the engine is a stub whose database constructor throws
    "reached-db" (an open that passed every check), `fetch` is the test's, and the page store is a Map backend."""
    for name in ("query.js", "engine.js", "progress.js", "net.js", "pagestore.js", "worker.js"):
        text = (SITE / name).read_text()
        for dep in ("query", "engine", "progress", "net", "pagestore"):
            text = text.replace(f"./{dep}.js", f"./{dep}.mjs")
        text = text.replace("./vendor/sqlite-wasm/sqlite3.mjs", "./sqlite3stub.mjs")
        if name == "pagestore.js":
            text = text.replace(
                "export async function idbBackend(factory = globalThis.indexedDB) {",
                "export async function idbBackend(factory = globalThis.indexedDB) {\n  if (globalThis.__backend) return globalThis.__backend;",
            )
        (tmp_path / name.replace(".js", ".mjs")).write_text(text)
    (tmp_path / "sqlite3stub.mjs").write_text(
        "export const t = async () => ({ capi: { sqlite3_vfs_find: () => true },"
        " oo1: { DB: class { constructor() { throw new Error('reached-db'); } } } });\n"
    )
    pre = """
globalThis.onmessage = null;
const replies = [];
globalThis.postMessage = (m) => { if (m.id !== undefined) replies.push(m); };
""" + STORE_JS.replace("./pagestore.mjs", "./pagestore.mjs").replace("const B = 8;", "const B = 512;") + """
// a SQLite file of `pages` pages of 512 bytes, page 0 a header carrying `tag` (user_version); page i filled with `fill`
function file(pages, tag, fill = 1) {
  const f = new Uint8Array(pages * 512).fill(fill);
  f.fill(0, 0, 100);
  f.set(new TextEncoder().encode('SQLite format 3\\0'));
  const v = new DataView(f.buffer);
  v.setUint16(16, 512); v.setUint32(28, pages); v.setUint32(60, tag);
  return f;
}
// a host: `files` maps address -> bytes; `redirect` maps address -> the address its answers say they came from;
// `down` lists addresses that throw (offline); `short` makes every answer one byte short
const net = { log: [], files: {}, redirect: {}, down: new Set(), short: false };
globalThis.fetch = async (u, opts) => {
  net.log.push(u);
  if (net.down.has(u)) throw new TypeError('Failed to fetch');
  const f = net.files[u];
  const [, a, b] = /bytes=(\\d+)-(\\d+)/.exec(opts.headers.Range);
  let body = f.slice(Number(a), Number(b) + 1);
  if (net.short) body = body.slice(0, body.length - 1);
  return { status: 206, url: net.redirect[u] || u, headers: { get: () => null }, arrayBuffer: async () => body.buffer };
};
await import('./worker.mjs');
let nextId = 1;
async function call(op, args) {
  const id = nextId++;
  globalThis.onmessage({ data: { id, op, args } });
  for (let i = 0; i < 200; i++) { const r = replies.find((x) => x.id === id); if (r) return r; await new Promise((res) => setTimeout(res, 5)); }
  return { id, ok: false, error: 'timeout' };
}
"""
    (tmp_path / "t.mjs").write_text(pre + body)
    out = subprocess.run(
        ["node", str(tmp_path / "t.mjs")],
        capture_output=True,
        text=True,
        timeout=60,
        check=True,
    )
    return json.loads(out.stdout.strip().splitlines()[-1])


@needs_node
def test_unpinned_open_refuses_a_newer_build_at_main_and_stores_nothing(
    tmp_path: Path,
) -> None:
    """Finding 1: the pinned address failed, the page opened HF `main`, which had moved to a newer build of the same size.
    The worker took page 0 from the store (no network compare) and fetched the rest from `main`: two builds mixed and saved
    under the old build's key. An unpinned open now always fetches page 0 and refuses ("stale-bootstrap") a header that
    isn't the bootstrap's build, by user_version or by the stored page 0."""
    out = run_worker(
        tmp_path,
        """
const OLD = file(8, 1, 3), NEW = file(8, 2, 4);
const boot = { sha256: 'old', bytes: OLD.length, page_size: 512, user_version: 1, prefetch: [[2, 3]], classes: [], version: 'v1' };
const be = backend();
globalThis.__backend = be;
const seed = new PageStore(be, buildKey(boot), 512, 1e6);
await seed.load(); seed.note(0, OLD.slice(0, 512)); seed.note(5, OLD.slice(5 * 512, 6 * 512)); await seed.flush();
const keysBefore = [...be._st.keys()].sort();
net.files['https://h/resolve/main/x.sqlite'] = NEW;
const stale = await call('open', { dbUrl: 'https://h/resolve/main/x.sqlite', boot, pinned: false });
// an older bootstrap without user_version: the stored page 0 is the comparison
const { user_version, ...oldBoot } = boot;
const stale2 = await call('open', { dbUrl: 'https://h/resolve/main/x.sqlite', boot: oldBoot, pinned: false });
await new Promise((r) => setTimeout(r, 30));
const keysAfter = [...be._st.keys()].sort();
const stored = (await be.runs(buildKey(boot))).map((r) => r.buf[r.buf.length - 1]).sort();
// main still holds this build: the unpinned open goes ahead (page 0 from the network, checked)
net.files['https://h/resolve/main/x.sqlite'] = OLD; net.log.length = 0;
const same = await call('open', { dbUrl: 'https://h/resolve/main/x.sqlite', boot, pinned: false });
const sameLog = net.log.slice();
// pinned: the stored page 0 is trusted (the address is a fixed version), no header request
net.files['https://h/resolve/v1/x.sqlite'] = OLD; net.log.length = 0;
const pinned = await call('open', { dbUrl: 'https://h/resolve/v1/x.sqlite', boot, pinned: true });
console.log(JSON.stringify({ stale: stale.error, stale2: stale2.error, same: same.error, pinned: pinned.error,
  sameLog: sameLog.length, pinnedLog: net.log.length, unchanged: JSON.stringify(keysBefore) === JSON.stringify(keysAfter), stored }));
""",
    )
    assert out["stale"] == "stale-bootstrap" and out["stale2"] == "stale-bootstrap"
    assert out["unchanged"] and out["stored"] == [3, 3]  # nothing of the newer build reached the old build's store
    assert out["same"] == "reached-db" and out["sameLog"] >= 1  # header fetched, prefetch fetched
    assert out["pinned"] == "reached-db"


@needs_node
def test_header_checks_read_through_views_and_any_page_size(tmp_path: Path) -> None:
    """Findings 6 and 7: the header was read with `new DataView(b.buffer)` (wrong when the bytes are a view at an offset),
    and a bootstrap without page_size over a database whose pages aren't 4096 bytes answered "stale-bootstrap" forever."""
    out = run_worker(
        tmp_path,
        """
const F = file(16, 7, 1);
const big = new Uint8Array(1000 + F.length); big.set(F, 1000);
const view = big.subarray(1000, 1000 + 512);
const h = readHeader(view);
const ok = headerMatches({ bytes: F.length, page_size: 512, user_version: 7 }, view);
const wrongTag = headerMatches({ bytes: F.length, user_version: 8 }, view);
const wrongSize = headerMatches({ bytes: F.length + 512 }, view);
const noPage = headerMatches({ bytes: F.length }, view);
const junk = headerMatches({}, new Uint8Array(512));
globalThis.__backend = null;
net.files['https://h/db.sqlite'] = F;
const r = await call('open', { dbUrl: 'https://h/db.sqlite', boot: { bytes: F.length, classes: [], version: 'v' }, pinned: false });
console.log(JSON.stringify({ h, ok, wrongTag, wrongSize, noPage, junk, open: r.error }));
""".replace(
            "const F =",
            "const { readHeader, headerMatches } = await import('./pagestore.mjs');\nconst F =",
        ),
    )
    assert out["h"] == {"pageSize": 512, "bytes": 16 * 512, "tag": 7}
    assert out["ok"] and out["noPage"]
    assert not out["wrongTag"] and not out["wrongSize"] and not out["junk"]
    assert out["open"] == "reached-db"  # no page_size, 512-byte pages: opens instead of looping on stale-bootstrap


@needs_node
def test_a_short_range_answer_is_refused_and_never_stored(tmp_path: Path) -> None:
    """Finding 2: only the status (206) was checked, so a short body was sliced into the cache and the saved copy."""
    out = run_worker(
        tmp_path,
        """
const { rangeBody } = await import('./net.mjs');
const F = file(8, 1, 2);
const boot = { sha256: 's', bytes: F.length, page_size: 512, classes: [], version: 'v' };
const be = backend(); globalThis.__backend = be;
net.files['https://h/db.sqlite'] = F; net.short = true;
const r = await call('open', { dbUrl: 'https://h/db.sqlite', boot, pinned: true });
await new Promise((res) => setTimeout(res, 30));
const errs = [];
const tryIt = (...a) => { try { const b = rangeBody(...a); return b.length; } catch (e) { return e.message; } };
console.log(JSON.stringify({ open: r.error, stored: be._st.size,
  exact: tryIt(206, new ArrayBuffer(1024), 2, 2, 512, null),
  short: tryIt(206, new ArrayBuffer(1000), 2, 2, 512, null),
  long: tryIt(206, new ArrayBuffer(2000), 2, 2, 512, null),
  status: tryIt(200, new ArrayBuffer(1024), 2, 2, 512, null),
  wrongStart: tryIt(206, new ArrayBuffer(1024), 2, 2, 512, 'bytes 0-1023/9999'),
  eof: tryIt(206, new ArrayBuffer(100), 2, 2, 512, 'bytes 1024-1123/1124'),
  shortNotEof: tryIt(206, new ArrayBuffer(100), 2, 2, 512, 'bytes 1024-1123/9999') }));
""",
    )
    assert out["open"].startswith("range answer has 511 bytes") and out["stored"] == 0
    assert out["exact"] == 1024 and out["eof"] == 100
    for k in ("short", "long", "shortNotEof"):
        assert out[k].startswith("range answer has"), k
    assert out["status"].startswith("range request answered 200")
    assert out["wrongStart"] == "range answer starts at 0, asked 1024"


@needs_node
def test_a_network_failure_at_the_cdn_retries_from_home(tmp_path: Path) -> None:
    """Finding 3: after a redirect the CDN address is used directly; a non-206 answer went back home, but a thrown
    network error (offline, DNS) at the CDN failed without trying the address we were given."""
    out = run_worker(
        tmp_path,
        """
const { viaHome, viaHomeAsync } = await import('./net.mjs');
const F = file(8, 1, 2);
const boot = { bytes: F.length, page_size: 512, prefetch: [[3, 2]], classes: [], version: 'v' };
globalThis.__backend = null;
net.files['https://hf/main'] = F; net.redirect['https://hf/main'] = 'https://cdn/signed';
net.down.add('https://cdn/signed');
const r = await call('open', { dbUrl: 'https://hf/main', boot, pinned: false });
const calls = [];
const get = (u) => { calls.push(u); if (u === 'cdn') throw new Error('offline'); return u; };
const s1 = viaHome('cdn', 'home', get);
let s2; try { viaHome('home', 'home', (u) => { calls.push(u); throw new Error('down'); }); } catch (e) { s2 = e.message; }
const a1 = await viaHomeAsync('cdn', 'home', async (u) => { calls.push(u); if (u === 'cdn') throw new Error('x'); return u; });
console.log(JSON.stringify({ open: r.error, log: net.log, s1, s2, a1, calls }));
""",
    )
    assert out["open"] == "reached-db"
    assert out["log"] == ["https://hf/main", "https://cdn/signed", "https://hf/main"]
    assert out["s1"] == "home" and out["s2"] == "down" and out["a1"] == "home"
    assert out["calls"] == ["cdn", "home", "home", "cdn", "home"]


@needs_node
def test_page_cache_at_the_cap_evicts_to_make_room(tmp_path: Path) -> None:
    """Finding 4: flush() skipped every run that didn't fit, so a full store froze: new pages were never kept. It now
    evicts the least recently used runs (not ones read since the last flush) in the transaction that writes the new run."""
    out = run_node(
        tmp_path,
        STORE_JS
        + """
let clock = 0;
const writes = [];
const be = backend();
const w = be.write.bind(be);
be.write = async (rs, ss, drop = []) => { writes.push({ runs: rs.map((r) => r.start), drop: drop.map((k) => Number(k.split('/')[1])) }); return w(rs, ss); };
const realWrite = be.write;
be.write = async (rs, ss, drop = []) => { await be.remove(drop); return realWrite(rs, ss, drop); };
const cap = 10 * B;
const a = new PageStore(be, 'k', B, cap, () => ++clock);
await a.load();
a.note(0, buf(3)); await a.flush();       // t=1
a.note(10, buf(3)); await a.flush();      // t=2
a.note(20, buf(3)); await a.flush();      // t=3   9 of 10 blocks
a.markUsed(0);                            // run 0 read again: not a victim
a.note(30, buf(3)); await a.flush();      // needs room: evict 10 (oldest unused), then 20 to get down to KEEP
const kept = [...be._st.values()].map((s) => s.start).sort((x, y) => x - y);
const huge = new PageStore(be, 'k', B, cap, () => ++clock); await huge.load();
huge.note(40, buf(11)); await huge.flush(); // bigger than the cap: skipped, nothing evicted for it
const afterHuge = [...be._st.values()].map((s) => s.start).sort((x, y) => x - y);
const b = new PageStore(be, 'k', B, cap, () => ++clock);
const runs = await b.load();
console.log(JSON.stringify({ kept, afterHuge, last: writes[writes.length - 1], total: a.total() / B, owner: a.owner.has(10),
  reload: runs.map((r) => r.start).sort((x, y) => x - y) }));
""",
    )
    assert out["kept"] == [0, 30] and out["afterHuge"] == [0, 30] and out["reload"] == [0, 30]
    assert out["last"] == {"runs": [30], "drop": [10, 20]}  # one write call: new run and evictions together
    assert out["total"] == 6 and out["owner"] is False


@needs_node
def test_a_bootstrap_is_saved_only_after_it_opened(tmp_path: Path) -> None:
    """Finding 5: the network's bootstrap was saved before it opened, so one published before its database (or an
    unreadable one) replaced a known-good copy. Now: saved as known-good only after open; a newer one seen in the
    background waits beside it as `next`, is tried first next time, and is dropped when it fails."""
    out = boot_flow(
        tmp_path,
        """
// first visit, the network's copy can't open: nothing is saved
const s0 = mem(); let e0 = null;
try { await openIndex({ storage: s0, url: URL0, fetchBoot: async () => A, open: async () => { throw new Error('nope'); } }).ready; } catch (e) { e0 = e.message; }
// known-good A saved; the network has B, whose database isn't published yet
const st = mem(saved(A)); const opened = [];
const op = async (b) => { opened.push(b.version); if (b.version === 'v2') throw new Error('stale-bootstrap'); return 'ok'; };
const one = openIndex({ storage: st, url: URL0, fetchBoot: async () => B, open: op });
await one.ready; await later(20);
const afterOne = { good: readSaved(st, URL0).version, next: readNext(st, URL0)?.version };
// next visit: B is tried first, fails, A opens; B is dropped, A stays
const two = openIndex({ storage: st, url: URL0, fetchBoot: async () => { await later(50); return B; }, open: op });
const r2 = await two.ready;
const afterTwo = { good: readSaved(st, URL0).version, next: readNext(st, URL0)?.version ?? null, from: r2.from, v: r2.boot.version };
// B's database is up: the next visit opens A (B failed last time, so it isn't pending) and its check pends B again;
// the visit after opens B and makes it the known-good copy
const op2 = async (b) => { opened.push(b.version); return 'ok'; };
await later(80);
const three = openIndex({ storage: st, url: URL0, fetchBoot: async () => B, open: op2 });
const r3 = await three.ready; await later(20);
const four = openIndex({ storage: st, url: URL0, fetchBoot: async () => B, open: op2 });
const r4 = await four.ready; await later(20);
console.log(JSON.stringify({ e0, s0: readSaved(s0, URL0), afterOne, afterTwo, opened, r3: r3.boot.version, r4: r4.boot.version, good4: readSaved(st, URL0).version }));
""",
    )
    assert out["e0"] == "nope" and out["s0"] is None
    assert out["afterOne"] == {"good": "v1", "next": "v2"}
    assert out["afterTwo"] == {"good": "v1", "next": None, "from": "saved", "v": "v1"}
    # visit 2: v2 (pending) fails, v1 opens and v2 is not pended again in that visit; visit 3: v1, pends v2; visit 4: v2
    assert out["opened"] == ["v1", "v2", "v1", "v1", "v2"]
    assert out["r3"] == "v1" and out["r4"] == "v2" and out["good4"] == "v2"


# ---------------------------------------------------------------------- stale index warning (31 Dec handover review)
@needs_node
def test_stale_days_counts_only_past_the_limit(tmp_path: Path) -> None:
    """No signal leaves the browser, so the page itself must say when the nightly stopped: > 3 days old is flagged."""
    got = run_node(
        tmp_path,
        """import { staleDays, STALE_DAYS } from "./boot.mjs";
const now = Date.UTC(2026, 11, 31, 12, 0);
console.log(JSON.stringify([STALE_DAYS, staleDays("2026-12-30T02:00:00Z", now), staleDays("2026-12-28T13:00", now),
  staleDays("2026-12-27T02:00:00Z", now), staleDays("2026-12-20", now), staleDays("", now), staleDays(null, now),
  staleDays("garbage", now)]));""",
    )
    assert got == [3, 0, 0, 4, 11, 0, 0, 0]


def test_footer_shows_the_stale_warning() -> None:
    src = (SITE / "app.js").read_text()
    foot = src[src.index("function footer()") :]
    foot = foot[: foot.index("\n}\n")]
    assert "staleDays(meta.built_at || boot.built_at)" in foot and 'class: "stale"' in foot
    assert "#build .stale" in (SITE / "style.css").read_text()
