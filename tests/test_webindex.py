"""The static search page: the web build of the public snapshot, the range server it is tested with, and query.js."""

import contextlib
import gzip
import json
import shutil
import sqlite3
import subprocess
import threading
import urllib.error
import urllib.request

import pytest

from principia import paths, unified_export, webindex
from principia.litkit import net, textfold
from tools import range_server

PAPER = {
    "id": "corpus:terras",
    "cid": "openalex:W1",
    "source": "corpus",
    "kind": "work",
    "subkind": "paper",
    "trust": "refereed",
    "status": "n/a",
    "title": "A stopping time problem on the positive integers",
    "text": "Periodicity of the parity vector for the 3x+1 map.",
    "url": "https://doi.org/10.4064/x",
    "date": "1976",
    "authors": ["Riho Terras"],
    "ids": {"doi": ["10.4064/x"], "openalex": ["W1"]},
    "signals": {"pagerank": 0.5, "red_flags": ["retracted"]},
}
NOTE = {
    "id": "notes:n-0123456789",
    "cid": "principia:note:n-0123456789",
    "source": "notes",
    "kind": "internal",
    "subkind": "note",
    "status": "n/a",
    "title": "Parity periodicity recap",
    "date": "2026-12-20",
    "authors": ["someone"],
    "links": [
        {"rel": "mentions", "target": "doi:10.4064/x"},
        {"rel": "mentions", "target": "doi:10.9999/absent"},
        {"rel": "mentions", "target": "stacks:0AAA"},
    ],
}
LEAN = {
    "id": "stacks:lean:Demo.sidonBound_of_odd",
    "cid": "stacks:0AAA",
    "source": "stacks",
    "kind": "formal",
    "subkind": "decl",
    "status": "n/a",
    "title": "Demo.sidonBound_of_odd",
    "ids": {"lean": ["Demo.sidonBound_of_odd"]},
    "extra": {"lean_name": "Demo.sidonBound_of_odd", "module": "Demo", "line": 3},
}


def snapshot(folder, records):
    p = folder / "unified_public.jsonl.gz"
    with (
        open(p, "wb") as raw,
        gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as f,
    ):
        for r in records:
            f.write(unified_export.line_of(r).encode())
    man = {
        "built_at": "2026-12-24T00:00:00Z",
        "version": "3.2026-12-24",
        "release": "index-2026-12-24",
        "source_commit": "abcdef1234567890",
        "sha256": unified_export.sha256_file(str(p)),
    }
    unified_export.manifest_path(p).write_text(json.dumps(man))
    return p


@pytest.fixture(scope="module")
def built(tmp_path_factory):
    d = tmp_path_factory.mktemp("web")
    snap = snapshot(d, [LEAN, NOTE, PAPER])
    boot = webindex.build(snap, d / "a", log=lambda _m: None)
    webindex.build(snap, d / "b", log=lambda _m: None)
    return d, boot


def test_same_snapshot_same_bytes(built):
    d, boot = built
    for name in (webindex.DB_NAME, webindex.BOOTSTRAP):
        assert (d / "a" / name).read_bytes() == (d / "b" / name).read_bytes()
    assert boot["bytes"] == (d / "a" / webindex.DB_NAME).stat().st_size
    assert boot["prefetch"] and all(
        a + n - 1 <= boot["bytes"] // boot["page_size"] for a, n in boot["prefetch"]
    )


def test_only_allowlisted_columns_and_no_triage(built):
    d, boot = built
    with contextlib.closing(sqlite3.connect(d / "a" / webindex.DB_NAME)) as db:
        _check_columns(db, d, boot)


def _check_columns(db, d, boot):
    tables = [
        t
        for (t,) in db.execute(
            "SELECT name FROM sqlite_schema WHERE type='table' AND name NOT LIKE 'sqlite_%'"
        )
    ]
    cols = {
        t: [r[1] for r in db.execute(f"PRAGMA table_info({t})")]
        for t in tables
        if not t.startswith("fts")
    }
    assert cols == {
        "meta": ["k", "v"],
        "card": [
            "rid",
            "cls",
            "source",
            "kind",
            "subkind",
            "trust",
            "status",
            "title",
            "who",
            "date",
            "url",
            "flags",
            "pr",
            "snip",
            "adate",
            "almanac_ok",
            "has_lean",
        ],
        "detail": [
            "rid",
            "cid",
            "body",
            "authors",
            "ids",
            "tags",
            "extra",
            "external",
            "signals",
            "fields",
        ],
        "ids": ["value", "scheme", "rid"],
        "outl": ["rid", "rel", "other"],
        "inl": ["rid", "rel", "other"],
        "related": ["rid", "n", "other", "w", "via", "ex"],
        "author": ["surname_norm", "display", "n"],
        "facet": ["part", "data"],
    }
    dump = "\n".join(db.iterdump()) + (d / "a" / webindex.BOOTSTRAP).read_text()
    assert "triaged" not in dump
    assert db.execute("SELECT flags FROM card WHERE source='corpus'").fetchone() == (
        "retracted",
    )


@pytest.mark.parametrize(
    "extra",
    [
        {"vibes": "x"},
        {"body": "x"},
        {"statements": "x"},
        {"signals": {"triage": "untriaged"}},
        {"signals": {"red_flags": ["triaged off-topic"]}},
    ],
)
def test_a_non_public_field_refuses_the_build(tmp_path, extra):
    snap = snapshot(tmp_path, [{**PAPER, **extra}])
    with pytest.raises(ValueError, match="refused"):
        webindex.build(snap, tmp_path / "out", log=lambda _m: None)
    assert not (tmp_path / "out" / webindex.DB_NAME).exists()


def test_search_links_and_lookups(built):
    d, boot = built
    with contextlib.closing(sqlite3.connect(d / "a" / webindex.DB_NAME)) as db:
        _check_search(db, d, boot)


def _check_search(db, d, boot):
    rid = {s: r for r, s in db.execute("SELECT rid, source FROM card")}
    cls = {c["key"]: c for c in boot["classes"]}
    assert (
        cls["papers"]["lo"] == cls["papers"]["hi"] == rid["corpus"]
    )  # rowid ranges are the class filter
    assert cls["lean"]["lo"] == rid["stacks"]

    def hits(q):
        return {
            r for (r,) in db.execute("SELECT rowid FROM fts WHERE fts MATCH ?", (q,))
        }

    assert hits('"periodicity"') == {rid["corpus"], rid["notes"]}
    assert hits('"terras"') == {rid["corpus"]}  # author
    assert hits('"3xp1"') == {rid["corpus"]}  # the map folds like the local index
    assert hits('"sidon bound"') == {rid["stacks"]}  # CamelCase split
    assert hits('"10 4064 x"') == {rid["corpus"]}  # DOI as text
    look = "SELECT rid FROM ids WHERE value=?"
    assert db.execute(look, ("demo.sidonbound_of_odd",)).fetchone() == (rid["stacks"],)
    assert db.execute(look, ("10.4064/x",)).fetchone() == (rid["corpus"],)
    # a note cites the DOI although the paper's own cid is its OpenAlex id
    assert db.execute(
        "SELECT other FROM inl WHERE rid=? AND rel='mentions'", (rid["corpus"],)
    ).fetchall() == [(rid["notes"],)]
    # related says why: co-mentioned by one record (the note, 2 resolved targets), weight 1/ln(1+2)
    assert db.execute(
        "SELECT n, other, w, via, ex FROM related WHERE rid=?", (rid["corpus"],)
    ).fetchall() == [(0, rid["stacks"], 0.9102, 1, rid["notes"])]
    external = json.loads(
        db.execute(
            "SELECT external FROM detail WHERE rid=?", (rid["notes"],)
        ).fetchone()[0]
    )
    assert external == [["mentions", "doi:10.9999/absent", "https://doi.org/10.9999/absent"]]
    assert [c["source"] for c in boot["top"]] == ["corpus"] and boot["newest"][0][
        "source"
    ] == "notes"


def test_meta_and_bootstrap_carry_the_build(built):
    """24 Dec (Farmhand feedback): the database says what built it, from which commit and release, and where its schema is."""
    d, boot = built
    with contextlib.closing(sqlite3.connect(d / "a" / webindex.DB_NAME)) as db:
        meta = dict(db.execute("SELECT k, v FROM meta"))
    assert meta["built_at"] == "2026-12-24T00:00:00Z" and meta["version"] == "3.2026-12-24"
    assert meta["release"] == "index-2026-12-24" and meta["git_short"] == "abcdef1234"
    assert meta["builder"] == webindex.BUILDER and meta["schema_doc"].endswith("/llms.txt")
    assert json.loads(meta["class_counts"]) == {
        "papers": 1,
        "notes": 1,
        "conjectures": 0,
        "atlas": 0,
        "statements": 0,
        "lean": 1,
        "project": 0,
    }
    assert boot["release"] == "index-2026-12-24" and boot["git_commit"].startswith(
        "abcdef1234"
    )


def test_header_user_version_is_the_bootstrap_build_tag(built, tmp_path):
    """31 Dec (Sonata, Farmhand finding 1): on HF `main` the page must tell a newer build of the same size from the one its
    bootstrap describes. The header's user_version is a per-build tag the bootstrap carries; another snapshot gets another."""
    d, boot = built
    head = (d / "a" / webindex.DB_NAME).read_bytes()[:100]
    assert head[:15] == b"SQLite format 3"
    assert int.from_bytes(head[60:64], "big") == boot["user_version"] > 0
    snap = snapshot(tmp_path, [LEAN, NOTE])
    other = webindex.build(snap, tmp_path / "o", log=lambda _m: None)
    assert other["user_version"] != boot["user_version"]


def test_every_record_gets_a_link_and_a_clean_title():
    """24 Dec: notes (no url in the snapshot), Stacks Lean declarations and repo files showed no link at all, and corpus
    papers had their authors and venue folded into the title."""
    note = webindex.view({**NOTE, "lead": "First sentence. \u2026"})
    assert note["url"].endswith("/notes?note=n-0123456789")
    assert note["text"] == "First sentence. \u2026"  # the lead is a note's only text
    decl = {
        "id": "stacks:lean:Foo.bar",
        "source": "stacks",
        "kind": "formal",
        "extra": {
            "core_or_frontier": "Frontier",
            "module": "AlgebraicGeometry.Stacks.Inertia",
            "line": 408,
            "repo": "AxiomMath/Stacks",
        },
    }
    assert webindex.public_url(decl) == (
        "https://github.com/AxiomMath/Stacks/blob/main/StacksFrontier/AlgebraicGeometry/Stacks/Inertia.lean#L408"
    )
    memo = {"id": "work:x/NOTE.md", "source": "work", "url": "work/x/NOTE.md"}
    assert webindex.public_url(memo).endswith("/principia-coordinator/blob/main/work/x/NOTE.md")
    bare = {"id": "corpus:W9", "source": "corpus", "ids": {"openalex": ["W9"]}}
    assert webindex.public_url(bare) == "https://openalex.org/W9"
    cited = webindex.view(
        {
            "id": "corpus:W7",
            "source": "corpus",
            "title": "Benjamin Frohman (2026) Finite-Prefix Terras Bounds in Lean 4. Zenodo (CERN)",
        }
    )
    assert cited["authors"] == ["Benjamin Frohman"]
    assert cited["title"] == "Finite-Prefix Terras Bounds in Lean 4"
    assert cited["extra"]["venue"] == "Zenodo (CERN)"
    assert webindex.view(PAPER)["title"] == PAPER["title"]  # a plain title stays


# ---------------------------------------------------------------------- range server
def test_range_server_serves_partial_content(tmp_path):
    (tmp_path / "f.bin").write_bytes(bytes(range(100)))
    log = tmp_path / "req.log"
    srv = range_server.server(str(tmp_path), 0, log=str(log))
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    base = f"http://127.0.0.1:{srv.server_address[1]}/f.bin"

    def get(header=None):
        req = urllib.request.Request(base, headers={"Range": header} if header else {})
        with net.urlopen(req, timeout=5) as r:
            return r.status, r.headers.get("Content-Range"), r.read()

    try:
        assert get("bytes=10-13") == (206, "bytes 10-13/100", bytes([10, 11, 12, 13]))
        assert get("bytes=98-500") == (206, "bytes 98-99/100", bytes([98, 99]))
        assert get("bytes=-2")[2] == bytes([98, 99])
        assert get()[::2] == (200, bytes(range(100)))
        with pytest.raises(urllib.error.HTTPError) as e:
            get("bytes=100-101")
        assert e.value.code == 416
    finally:
        srv.shutdown()
        srv.server_close()
    assert "206\t4\t/f.bin\tbytes=10-13" in log.read_text()


# ---------------------------------------------------------------------- query.js
@pytest.mark.skipif(not shutil.which("node"), reason="node not installed")
def test_query_js_folds_like_the_index(tmp_path):
    words = [
        "3 x + 1 problem",
        "3x−1",
        "the square root",
        "Pro–Étale",
        "5n+1 orbits",
        "x+1y",
    ]
    (tmp_path / "query.mjs").write_text((paths.ROOT / "site" / "query.js").read_text())
    (tmp_path / "t.mjs").write_text(
        "import * as q from './query.mjs';\n"
        f"const words = {json.dumps(words)};\n"
        "console.log(JSON.stringify({canon: words.map(q.canon),\n"
        "  terms: q.terms('Terras AND (\"parity vector\") NEAR* title:x'),\n"
        "  match: [q.matchExpr('Terras \"parity vector\" -lean'), q.matchExpr('Krasikov OR Lagarias density'),\n"
        "          q.matchExpr('title:cycl* author:Eliahou'), q.matchExpr('a b', 'OR'), q.matchExpr('NEAR(a b) \"x\" OR'),\n"
        "          q.matchExpr('-only'), q.matchExpr('doi:10.1/x'), q.matchExpr('year:1976')],\n"
        "  filters: [q.filterSql('Lean year:2026.. kind:preprint'), q.filterSql(\"x source:corpus,fringe year:..1980 source:a'b\")],\n"
        "  words: q.highlightWords('title:cycl* \"parity vector\" -lean'),\n"
        "  ids: ['10.4064/aa-30', 'https://arxiv.org/abs/2103.04561v2', 'odd_reaches_one', 'PhaseSwitch', 'Terras', 'author:Lagarias'].map(q.idKeys),\n"
        "  range: q.rangeSql([{key:'a',lo:1,hi:5,n:5},{key:'b',lo:6,hi:-1,n:0}], new Set(['a','b'])),\n"
        "  cls: q.classCase([{key:'a',lo:1,hi:5,n:5},{key:'b',lo:6,hi:-1,n:0}], 'fts.rowid'),\n"
        "  state: [q.writeState(q.readState('search', '?q=a+b&in=papers,atlas&adv=1&sql=SELECT+1', ['papers']), ['papers']),\n"
        "          q.writeState(q.readState('', '', ['papers']), ['papers']), q.writeState(q.readState('search', '?q=x&in=papers', ['papers']), ['papers']),\n"
        "          q.writeState(q.readState('almanac', '?db=%2Fout%2Fx.sqlite&show=papers,lean&q=dropped', ['papers']), ['papers']),\n"
        "          q.writeState(q.readState('record', '?id=openalex:W1&q=terras', ['papers']), ['papers']),\n"
        "          q.writeState(q.readState('almanac', '?all=1', ['papers']), ['papers']),\n"
        "          q.writeState(q.readState('record', '?id=doi:10.1/x', ['papers']), ['papers'], 'path'),\n"
        "          q.writeState(q.readState('about', '?q=x&in=notes', ['papers']), ['papers'])],\n"
        "  pages: ['record/openalex:W7223548752?opt=3', 'record/?id=openalex:W7223548752', 'search/?q=x', 'about/', 'index.html', 'nope/', 'search/x'].map(q.locate),\n"
        "  same: JSON.stringify(q.readState('record', '?opt=3', ['papers'], 'openalex:W7223548752')) === JSON.stringify(q.readState('record', '?id=openalex:W7223548752', ['papers'])),\n"
        "  legacy: [['?q=x&c=papers,notes', ''], ['', '#r=openalex%3AW1'], ['', '#new'], ['?v=about', ''], ['?r=principia%3Anote%3An-01&q=a', ''],\n"
        "           ['?v=almanac&al=papers', ''], ['?db=x', ''], ['', '#top']].map(([s, h]) => q.upgradeLegacy(s, h, ['papers'])),\n"
        "  author: [q.authorQuery('Riho Terras'), q.authorQuery('A \\\"B\\\"  C')],\n"
        "  why: [q.relatedReasons({via: 3, w: 1.2, ex: {title: 'T'}, direct: [['in', 'refs'], ['in', 'refs']], who: 'Riho Terras, B et al.'}, ['Riho Terras']),\n"
        "        q.relatedReasons({via: 1, w: 0.5, direct: [], who: 'X'}, ['Y'])]}));\n"
    )
    r = subprocess.run(
        ["node", str(tmp_path / "t.mjs")],
        capture_output=True,
        text=True,
        timeout=30,
        check=True,
    )
    out = json.loads(r.stdout)
    assert [" ".join(c.split()) for c in out["canon"]] == [
        " ".join(textfold.canon(w).split()) for w in words
    ]
    # 24 Dec: the query language. User text reaches FTS5 only inside quoted strings; operators come from the parser.
    assert out["terms"] == ['"terras"', '"parity vector"', '"near" *', 'title : "x"']
    assert out["match"] == [
        '("terras" AND "parity vector") NOT "lean"',
        '("krasikov" OR "lagarias") AND "density"',
        'title : "cycl" * AND names : "eliahou"',
        '"a" OR "b"',
        '"near" AND "a" AND "b" AND "x"',  # NEAR( and a dangling OR are words, not operators
        "",  # nothing positive: no FTS query at all
        '"doi:10.1/x"',  # an unknown field is part of the word
        "",  # a filter alone
    ]
    assert out["filters"] == [
        "substr(c.date, 1, 4) BETWEEN '2026' AND '9999' AND (c.subkind IN ('preprint') OR c.kind IN ('preprint'))",
        "substr(c.date, 1, 4) BETWEEN '0000' AND '1980' AND c.source IN ('corpus', 'fringe')",  # a'b is refused
    ]
    assert out["words"] == ["cycl*", "parity", "vector"]
    assert out["ids"] == [
        ["10.4064/aa-30"],
        ["2103.04561"],
        ["odd_reaches_one"],
        ["phaseswitch"],
        [],
        [],  # a field query is not an id
    ]
    assert out["range"] == "(rowid BETWEEN 1 AND 5)"
    assert out["cls"] == "CASE WHEN fts.rowid BETWEEN 1 AND 5 THEN 'a' END"
    # every view is a copy-pasteable URL: state -> query string -> state is the identity, defaults left out
    # 24 Dec (round 3): pages are paths, state is the query string (defaults left out, fixed key order, readable commas)
    assert out["state"] == [
        "search/?q=a+b&in=papers,atlas&adv=1&sql=SELECT+1",
        "./",
        "search/?q=x",
        "almanac/?show=papers,lean&db=/out/x.sqlite",
        "record/?id=openalex:W1&q=terras",
        "almanac/?all=1",
        "record/doi:10.1%2Fx",  # path style (config RECORD_URL_STYLE)
        "about/",
    ]
    assert [p["page"] for p in out["pages"]] == ["record", "record", "search", "about", "", "", ""]
    assert out["pages"][0]["id"] == "openalex:W7223548752"
    assert out["same"]  # record/<id> and record/?id=<id> read as the same state
    # old links (?q=…&c=…, #r=…, #new) keep working
    assert out["legacy"] == [
        "search/?q=x&in=papers,notes",
        "record/?id=openalex:W1",
        "almanac/",
        "about/",
        "record/?id=principia:note:n-01&q=a",
        "almanac/?show=papers",
        None,
        None,
    ]
    assert out["author"] == ['author:"Riho Terras"', 'author:"A B C"']
    # related reasons: short chips; the long sentence (with the example citer) only in the tooltip
    chips, tip = out["why"][0]["chips"], out["why"][0]["tip"]
    assert [c["label"] for c in chips] == ["referred to by", "co-cited \u00d73", "same author"]
    assert "e.g. T" in tip and "3 records" in tip
    assert [c["label"] for c in out["why"][1]["chips"]] == ["co-cited"]


def test_hf_stage_puts_the_web_database_at_the_dataset_root(tmp_path, monkeypatch):
    """24 Dec: Farmhand reads unified_public.sqlite + bootstrap.json from the HF dataset root, so stage() must build them.
    (The HF table export has its own tests and a stricter schema than these fixtures; only the wiring is tested here.)"""
    from principia import hf_upload, unified_hf

    monkeypatch.setattr(unified_hf, "export_hf", lambda staging, snap: {"stub": 0})

    snap = snapshot(tmp_path, [LEAN, NOTE, PAPER])
    staging = tmp_path / "stage"
    counts = hf_upload.stage(snap.parent, staging)
    assert (staging / webindex.DB_NAME).stat().st_size == counts[webindex.DB_NAME] > 0
    assert (staging / webindex.BOOTSTRAP).is_file()


def test_target_url_links_ids_outside_the_index():
    """24 Dec (round 3): "Links outside the index" were plain text; one helper gives each its page, or none."""
    note = webindex.NOTE_URL
    cases = {
        "principia:note:n-4b55bd8061": note + "n-4b55bd8061",
        "principia:n-4b55bd8061": note + "n-4b55bd8061",
        "principia:part:m-6a09330e4810": "",  # a part's page is its chat thread, named by title: no URL from the id
        "doi:10.9999/absent": "https://doi.org/10.9999/absent",
        "oa:doi:10.5281/zenodo.1": "https://doi.org/10.5281/zenodo.1",
        "arxiv:2103.04561": "https://arxiv.org/abs/2103.04561",
        "oa:ax:2502.20642": "https://arxiv.org/abs/2502.20642",
        "openalex:W1": "https://openalex.org/W1",
        "oa:W123": "https://openalex.org/W123",
        "gh:dleen/math": "https://github.com/dleen/math",
        "github:noslash": "",
        "stacks:0AAA": "https://stacks.math.columbia.edu/tag/0AAA",
        "https://example.org/x": "https://example.org/x",
        "erd:primes/E0004": "",
        "doi:10.1/has space": "",
    }
    assert {t: webindex.target_url(t) for t in cases} == cases


def test_external_links_carry_their_url(built):
    d, boot = built
    with contextlib.closing(sqlite3.connect(d / "a" / webindex.DB_NAME)) as db:
        ext = json.loads(
            db.execute(
                "SELECT external FROM detail WHERE cid = ?", (NOTE["cid"],)
            ).fetchone()[0]
        )
    assert ["mentions", "doi:10.9999/absent", "https://doi.org/10.9999/absent"] in ext
    assert boot["id_urls"]["doi"] == "https://doi.org/"
    assert boot["id_urls"]["note"] == webindex.NOTE_URL


def test_top_notes_rank_by_people_not_volume():
    """24 Dec (round 3): one author's run of compute notes gave a note 1,113 citers; rank by distinct citing authors."""
    db = sqlite3.connect(":memory:")
    db.executescript(webindex.SCHEMA)

    def note(i, who, date, targets=()):
        return {
            **NOTE,
            "id": f"notes:n-{i:010x}",
            "cid": f"principia:note:n-{i:010x}",
            "authors": [who],
            "date": date,
            "title": f"note {i}",
            "links": [{"rel": "mentions", "target": t} for t in targets],
        }

    busy, liked = "principia:note:n-0000000001", "principia:note:n-0000000002"
    recs = [note(1, "a", "2026-12-20"), note(2, "b", "2026-12-21")]
    recs += [note(10 + i, "bot", "2026-12-22", [busy]) for i in range(5)]
    recs += [note(20 + i, f"p{i}", "2026-12-22", [liked]) for i in range(3)]
    recs.append(note(30, "c", "2026-12-23", ["principia:note:n-0000000003"]))  # cites note 3
    recs.append(note(3, "old", "2026-12-19"))
    webindex.fill(db, recs)
    top = webindex.top_notes(db, "2026-12-24T00:00:00Z")
    assert top["days"] == 7
    first = top["cards"][0]
    assert (first["title"], first["people"], first["hits"]) == ("note 2", 3, 3)
    assert [c["title"] for c in top["cards"]] == ["note 2", "note 1", "note 3"]  # 3 people, 1 (5 hits), 1 (1 hit)
    assert webindex.top_notes(db, "")["cards"] == []
    db.close()


def _paper(key, title, **kw):
    return {
        "id": key,
        "cid": key,
        "source": key.split(":")[0],
        "kind": "work",
        "subkind": "paper",
        "status": "n/a",
        "title": title,
        "date": "2026-12-19",
        **kw,
    }


def test_almanac_floor_hides_off_topic_manuscripts():
    """24 Dec (#566): the live Almanac opened with AI manuscripts on other problems (Tate-Shafarevich, BSD, Beal)."""
    off = [
        _paper(f"oam:{i}", t, trust="ai-written", subkind="manuscript")
        for i, t in enumerate(
            (
                "Finiteness of Tate Shafarevich groups of abelian varieties over number fields",
                "On the Birch and Swinnerton Dyer Conjecture for elliptic curves over Q",
                "Beals conjecture for exponents at least three",
                "The Erdos Mollin Walsh conjecture on consecutive powerful numbers",
            )
        )
    ]
    keep = [
        _paper("corpus:terras", "A stopping time problem on the positive integers"),
        _paper("corpus:lagarias", "The 3x+1 problem and its generalizations"),
        _paper("corpus:new", "Source rigidity in Collatz dynamics"),
        # \bterras\b missed the name followed by a Japanese particle (found on the live corpus, 24 Dec)
        _paper("corpus:ja", "Terrasの係数停止回数問題に関する研究ノート"),
        _paper(
            "corpus:cited",
            "Linear forms in two logarithms",
            links=[{"rel": "cites", "target": "corpus:lagarias"}],
        ),
        _paper("corpus:noted", "A density theorem for S-units"),
    ]
    note = {**NOTE, "links": [{"rel": "mentions", "target": "corpus:noted"}]}
    db = sqlite3.connect(":memory:")
    db.executescript(webindex.SCHEMA)
    webindex.fill(db, off + keep + [note])
    shown = dict(db.execute("SELECT title, almanac_ok FROM card"))
    assert [shown[r["title"]] for r in off] == [0, 0, 0, 0]
    assert [shown[r["title"]] for r in keep] == [1] * len(keep)
    assert shown[note["title"]] == 1
    boot = webindex.bootstrap(db, "2026-12-24T00:00:00Z")
    assert {c["title"] for c in boot["newest"]} == {r["title"] for r in [*keep, note]}
    db.close()


def test_almanac_lists_year_only_papers_by_the_day_they_entered():
    """24 Dec (#566): corpus papers carry only a year, so none ever appeared; the newest paper was an AI manuscript."""
    day = webindex.almanac_date
    seen = {"first_seen": "2026-12-23"}
    assert day({"date": "2026", "extra": seen}) == "2026-12-23"
    assert day({"date": "2025", "extra": seen}) == "2026-12-23"
    assert day({"date": "1976", "extra": seen}) is None  # an old paper added late is not new
    assert day({"date": "2026"}) is None
    assert day({"date": "2026-12-19", "extra": seen}) == "2026-12-19"
    assert "first_seen" in unified_export.EXTRA_OK


def test_page_stubs_match_the_shell():
    """Every page path is a committed copy of site/index.html (static host, HTTP 200); stale copies fail here."""
    from tools import farmhand_pages

    site = paths.ROOT / "site"
    shell = (site / "index.html").read_text(encoding="utf-8")
    for page in farmhand_pages.PAGES:
        stub = (site / page / "index.html").read_text(encoding="utf-8")
        assert stub == farmhand_pages.stub(shell, page), (
            f"site/{page}/index.html is stale: run python3 -I tools/farmhand_pages.py"
        )
        assert '<base href="../">' in stub
    assert "base-uri 'self'" in shell and '<base href="./">' in shell


# ---- one card per work (Farmhand, 24 Dec): the works table next to the snapshot merges a paper's copies
CARD = {
    "id": "ccc:Terras1976",
    "cid": "ccc:Terras1976",
    "source": "ccc",
    "kind": "work",
    "subkind": "paper",
    "trust": "curated",
    "status": "n/a",
    "title": "A stopping time problem on the positive integers",
    "date": "1976",
    "authors": ["Riho Terras"],
    "tags": ["ccchallenge"],
}
STUB = {
    "id": "missing:openalex:W9",
    "cid": "openalex:W9",
    "source": "missing",
    "kind": "work",
    "subkind": "paper",
    "trust": "unreviewed",
    "status": "missing",
    "title": "Wild and Wooley Numbers",
    "date": "2004",
    "authors": ["Jeffrey C. Lagarias"],
    "url": "http://arxiv.org/abs/math/0411141",
    "ids": {"arxiv": ["math/0411141"], "openalex": ["W9"]},
    "tags": ["missing"],
    "stub": True,
}
WW_CARD = {**CARD, "id": "ccc:Lagarias2006", "cid": "ccc:Lagarias2006", "title": "Wild and Wooley Numbers",
           "date": "2006", "authors": ["Jeffrey C. Lagarias"]}  # fmt: skip
CITER = {**NOTE, "id": "notes:n-aaaaaaaaaa", "cid": "principia:note:n-aaaaaaaaaa",
         "links": [{"rel": "cites", "target": "ccc:Terras1976"}]}  # fmt: skip


def works_table(folder, rows):
    from principia import unified_tables as T

    p = folder / T.WORKS_FILE
    with gzip.open(p, "wt", encoding="utf-8") as f:
        for r in rows:
            f.write(json.dumps(r) + "\n")
    return p


def test_one_card_per_work_with_the_partner_link(tmp_path):
    snap = snapshot(tmp_path, [CARD, PAPER, STUB, WW_CARD, CITER])
    works_table(tmp_path, [
        {"id": "work:t", "title": "x", "n_members": 2, "members": [{"id": "corpus:terras"}, {"id": "ccc:Terras1976"}]},
        {"id": "work:w", "title": "x", "n_members": 2, "members": [{"id": "ccc:Lagarias2006"}, {"id": "missing:openalex:W9"}]},
    ])  # fmt: skip
    webindex.build(snap, tmp_path / "w", log=lambda _m: None)
    with contextlib.closing(sqlite3.connect(tmp_path / "w" / webindex.DB_NAME)) as db:
        cards = db.execute(
            "SELECT rid, source, title, url, trust, status FROM card WHERE cls=0"
        ).fetchall()
        assert len(cards) == 2  # Terras: corpus + ccc; Wild and Wooley: ccc card + stub
        by = {c[1]: c for c in cards}
        assert by["corpus"][4] == "refereed"
        ww = by["ccc"]
        assert (
            ww[2] == "Wild and Wooley Numbers"
            and ww[3] == "http://arxiv.org/abs/math/0411141"
        )
        assert (
            ww[4] == "curated" and ww[5] == "n/a"
        )  # held card's status, not the stub's "missing"
        extra = json.loads(
            db.execute(
                "SELECT extra FROM detail WHERE rid=?", (by["corpus"][0],)
            ).fetchone()[0]
        )
        assert extra["merged_from"] == ["ccc:Terras1976"]
        look = "SELECT rid FROM ids WHERE value=? AND scheme='cid'"
        assert db.execute(look, ("ccc:terras1976",)).fetchone() == (
            by["corpus"][0],
        )  # old permalink resolves
        citer = db.execute(
            "SELECT rid FROM card WHERE title=?", (CITER["title"],)
        ).fetchall()
        assert db.execute(
            "SELECT other FROM outl WHERE rid=?", citer[0]
        ).fetchall() == [(by["corpus"][0],)]


def test_merge_work_rules():
    from principia import unified_tables as T

    m = T.merge_work([WW_CARD, STUB])
    assert (
        m["id"] == "ccc:Lagarias2006"
        and m["trust"] == "curated"
        and m["status"] == "n/a"
    )
    assert m["ids"] == {"arxiv": ["math/0411141"], "openalex": ["W9"]}
    assert m["tags"] == [
        "ccchallenge"
    ]  # the stub's "missing" tag does not follow a held work
    assert m["extra"]["merged_from"] == ["missing:openalex:W9", "openalex:W9"]
    only_stubs = T.merge_work(
        [
            STUB,
            {**STUB, "id": "missing:doi:x", "cid": "doi:x", "status": "missing-closed"},
        ]
    )
    assert only_stubs["status"] == "missing" and only_stubs["tags"] == [
        "missing"
    ]  # no member held
    assert T.merge_work([PAPER]) is PAPER
    assert T.head_key(PAPER, 0) < T.head_key(CARD, 3) and T.head_key(
        STUB, 4
    ) > T.head_key(CARD, 3)


def test_merged_corpus_head_keeps_its_clean_title(tmp_path):
    """A corpus head stores authors inside its citation title; the ccc card's authors must not stop the split (24 Dec)."""
    cite = {
        **PAPER,
        "authors": [],
        "title": "Riho Terras (1976) A stopping time problem on the positive integers. Acta Arithmetica",
    }
    snap = snapshot(tmp_path, [cite, CARD])
    works_table(tmp_path, [{"id": "work:t", "title": "x", "n_members": 2,
                            "members": [{"id": "corpus:terras"}, {"id": "ccc:Terras1976"}]}])  # fmt: skip
    webindex.build(snap, tmp_path / "w", log=lambda _m: None)
    with contextlib.closing(sqlite3.connect(tmp_path / "w" / webindex.DB_NAME)) as db:
        assert db.execute("SELECT title, who FROM card").fetchall() == [
            ("A stopping time problem on the positive integers", "Riho Terras")
        ]


def test_repo_paper_is_a_paper_and_has_lean_is_a_card_column():
    """#562: a paper PDF in a GitHub repo (subkind preprint) lands in Papers, its repo's other files in project.
    #558: extra.has_lean (Zenodo, GitHub or arXiv Lean) is the card column the has-Lean facet filters on."""
    repo_paper = {
        "id": "github:duyvt6663/collatz/paper/synchronized-pairs/main.pdf",
        "source": "github",
        "kind": "work",
        "subkind": "preprint",
        "trust": "unreviewed",
        "status": "n/a",
        "title": "Synchronized pairs in the Collatz map",
        "text": "We count ordered synchronized pairs in a finite interval.",
        "authors": ["Duy Khanh Le", "Hai Nam Duong"],
        "ids": {"github": ["duyvt6663/collatz"]},
        "extra": {"repo": "duyvt6663/collatz", "has_lean": True},
        "links": [{"rel": "part_of", "target": "github:duyvt6663/collatz"}],
    }
    readme = {**repo_paper, "id": "github:duyvt6663/collatz/README.md", "subkind": "repo-doc", "title": "Readme"}
    readme.pop("text")
    db = sqlite3.connect(":memory:")
    db.executescript(webindex.SCHEMA)
    webindex.fill(db, [repo_paper, readme, PAPER])
    rows = {t: (c, h) for t, c, h in db.execute("SELECT title, cls, has_lean FROM card")}
    assert rows["Synchronized pairs in the Collatz map"] == (webindex.CLS["papers"], 1)
    assert rows["Readme"] == (webindex.CLS["project"], 1)
    assert rows[PAPER["title"]] == (webindex.CLS["papers"], 0)
    hit = db.execute("SELECT rowid FROM fts WHERE fts MATCH 'synchronized pairs'").fetchall()
    assert hit
    db.close()


# ---------------------------------------------------------------------- 24 Dec: authors, rank tiers, facets (#563, #564)
PAPER2 = dict(
    {k: v for k, v in PAPER.items() if k != "text"},
    id="ccc:terras1979",
    cid="ccc:Terras1979",
    source="ccc",
    trust="curated",
    title="On the existence of a density",
    date="1979",
    url="https://example.org/t79",
    ids={},
    signals={},
)
# the miss of #564: AI-written web pages that repeat the surname in their titles, two copies from one site
AI_PAGES = [
    {
        "id": f"pa:{where}/terras-log-time",
        "cid": f"pa:{where}/terras-log-time",
        "source": "pa",
        "kind": "work",
        "subkind": "webpage",
        "trust": "ai-written",
        "status": "n/a",
        "title": "terras terras log time power saving",
        "url": f"https://example.org/{where}",
    }
    for where in ("formalizations", "sources")
]


@pytest.fixture(scope="module")
def ranked(tmp_path_factory):
    d = tmp_path_factory.mktemp("ranked")
    snap = snapshot(d, [*AI_PAGES, LEAN, NOTE, PAPER, PAPER2])
    boot = webindex.build(snap, d / "w", log=lambda _m: None)
    return d / "w", boot


def test_author_table_and_title_word_surnames(ranked):
    w, _boot = ranked
    with contextlib.closing(sqlite3.connect(w / webindex.DB_NAME)) as db:
        assert db.execute("SELECT * FROM author").fetchall() == [
            ("terras", "Riho Terras", 2)
        ]
    # a surname that is mostly a title word is never suggested (no author:Collatz)
    recs = [
        dict(PAPER, id=f"x{i}", title=f"Collatz problem {i}", authors=["L. Collatz"])
        for i in range(2)
    ] + [dict(PAPER, id=f"y{i}", title=f"collatz {i}", authors=["Z"]) for i in range(30)]
    assert all(sn != "collatz" for sn, _n, _c in webindex.author_rows(recs))
    assert webindex.surname("Jeffrey C. Lagarias") == "lagarias"
    assert webindex.surname("Lévy et al.") == "levy"


def test_rank_tiers_put_copies_and_ai_pages_last(ranked):
    w, boot = ranked
    copies = webindex.copy_ids(AI_PAGES)
    assert len(copies) == 1  # one of the two same-site same-title pages is a copy
    assert webindex.tier_of(AI_PAGES[0], copies) != webindex.TIER_NORMAL
    factors = sorted({t[2] for t in boot["tiers"]})
    assert 0.25 in factors and 0.5 in factors
    with contextlib.closing(sqlite3.connect(w / webindex.DB_NAME)) as db:
        order = [t for (t,) in db.execute("SELECT title FROM card WHERE cls = 0 ORDER BY rid")]
    assert order[-2:] == [AI_PAGES[0]["title"]] * 2  # the papers come first in rowid order


def test_facet_blob_round_trip(ranked):
    w, boot = ranked
    with contextlib.closing(sqlite3.connect(w / webindex.DB_NAME)) as db:
        blob = db.execute("SELECT data FROM facet WHERE part = 0").fetchone()[0]
        rid = dict(db.execute("SELECT title, rid FROM card"))
    fx = webindex.read_facets(blob)
    cols = fx["cols"]
    t76 = rid[PAPER["title"]]
    assert cols["year"][t76] == 1976 - webindex.YEAR_BASE
    assert cols["lean"][rid[LEAN["title"]]] == 2
    assert cols["lean"][t76] == 0
    # facet_pages names pages inside the file, so the page fetches them in one parallel batch
    pages = (w / webindex.DB_NAME).stat().st_size // boot["page_size"]
    assert boot["facet_pages"] and all(a + n - 1 <= pages for a, n in boot["facet_pages"])


def test_btrees_map_names_the_owner_of_every_page(ranked):
    """bootstrap.json `btrees` ([name, first page, count], 1-based) is what Analyze uses to name the table or index behind a
    page: runs inside the file, in order, without overlap; the schema page and the big tables are named; every page of the
    prefetch list falls in a named run."""
    w, boot = ranked
    pages = (w / webindex.DB_NAME).stat().st_size // boot["page_size"]
    runs = boot.get("btrees")
    if not runs:
        pytest.skip("this SQLite has no dbstat table")
    assert 0 < len(runs) <= 2000
    end = 0
    for name, first, n in runs:
        assert first > end and n >= 1 and first + n - 1 <= pages
        end = first + n - 1
    names = {r[0] for r in runs}
    assert {"sqlite_schema", "card", "fts_data"} <= names
    owned = {p for _, first, n in runs for p in range(first, first + n)}
    for first, n in boot["prefetch"]:
        assert any(p in owned for p in range(first, first + n))


@pytest.mark.skipif(not shutil.which("node"), reason="node not installed")
def test_terras_ranks_the_paper_first_and_suggests_the_author(ranked):
    """The regression input of #564 through the page's own code (site/engine.js via tools/farmhand_search.mjs)."""
    w, _boot = ranked
    from principia import webquery

    res = webquery.search("Terras", n=5, db=str(w))
    assert res["hits"][0]["title"] in (PAPER["title"], PAPER2["title"])
    assert [h["title"] for h in res["hits"]][-1] == AI_PAGES[0]["title"]
    assert webquery.eval_json(res)["concepts"] == [{"id": "author:Terras"}]
    # a typed filter goes through the facet table: only the 1976 paper is in 1970..1977
    res = webquery.search("Terras year:1970..1977", n=5, db=str(w))
    assert [h["title"] for h in res["hits"]] == [PAPER["title"]]
    res = webquery.search("is:lean", n=5, cats="lean,statements", db=str(w))
    assert [h["title"] for h in res["hits"]] == [LEAN["title"]]


@pytest.mark.skipif(not shutil.which("node"), reason="node not installed")
def test_filters_and_facets_are_one_state(tmp_path):
    """Typing has:lean and ticking the facet give the same URL; the box shows the filters as operators again."""
    (tmp_path / "query.mjs").write_text((paths.ROOT / "site" / "query.js").read_text())
    (tmp_path / "t.mjs").write_text(
        "import * as q from './query.mjs';\n"
        "const P = ['papers'];\n"
        "const url = (s) => q.writeState(q.readState('search', s, P), P);\n"
        "const st = q.readState('search', '?q=collatz&year=1970..1999&lean=is&kind=paper', P);\n"
        "console.log(JSON.stringify({\n"
        "  typed: url('?q=collatz+kind:paper+year:1970..1999+is:lean'),\n"
        "  ticked: url('?q=collatz&kind=paper&year=1970..1999&lean=is'),\n"
        "  venue: url('?q=x+venue:%22Acta+Arithmetica%22'),\n"
        "  box: q.boxText(st.q, st.f),\n"
        "  split: q.splitQuery('Terras has:lean trust:refereed'),\n"
        "  sur: [q.surnameTerms('Terras stopping'), q.surnameTerms('author:Terras'), q.asAuthorQuery('Terras stopping', 'Terras')],\n"
        "}));\n"
    )
    out = json.loads(
        subprocess.run(
            ["node", str(tmp_path / "t.mjs")],
            capture_output=True,
            text=True,
            timeout=30,
            check=True,
        ).stdout
    )
    assert out["typed"] == out["ticked"]
    assert "lean=is" in out["typed"] and "year=1970..1999" in out["typed"]
    assert "venue=Acta+Arithmetica" in out["venue"] or "venue=Acta%20Arithmetica" in out["venue"]
    assert out["box"].startswith("collatz ") and "is:lean" in out["box"]
    assert out["split"]["text"] == "Terras"
    assert out["split"]["f"]["lean"] == "has" and out["split"]["f"]["trust"] == ["refereed"]
    assert [t["key"] for t in out["sur"][0]] == ["terras", "stopping"]
    assert out["sur"][1] == []
    assert "author:Terras" in out["sur"][2]


def test_has_lean_feeds_the_lean_facet():
    """#558 x #563 merge: a work with extra.has_lean counts under has:lean (code 1), not is:lean (2)."""
    with_lean = dict(PAPER, id="github:o/r/paper.pdf", extra={"has_lean": True})
    assert webindex.lean_codes([PAPER, with_lean, LEAN], []) == [0, 1, 2]
    assert webindex.WEB_SCHEMA == "5"


def test_a_repos_files_are_distinct_cards_and_duplicate_cids_are_found():
    """#591: three files of one repo carried one cid (gh:owner/repo); every card needs its own permalink."""
    from principia.litsrc.base import cid_of

    n = "oceans20737/Collatz_Jacobsthal_3J5"
    recs = []
    for f in ("README.md", "REPORT_EN.pdf", "REPORT_JP.pdf"):
        r = {
            "id": f"github:{n}/{f}", "cid": cid_of("github", f"{n}/{f}"), "source": "github", "kind": "work",
            "subkind": "preprint", "trust": "unreviewed", "status": "n/a", "title": "3n+5 in Jacobsthal space",
            "text": "x", "authors": [], "ids": {"github": [n]},
        }  # fmt: skip
        recs.append(r)
    db = sqlite3.connect(":memory:")
    db.executescript(webindex.SCHEMA)
    webindex.fill(db, recs)
    assert webindex.duplicate_cids(db) == []
    ids = db.execute("SELECT rowid FROM fts WHERE fts MATCH 'jacobsthal'").fetchall()
    assert len(ids) == 3 and len({r[0] for r in ids}) == 3
    db.execute("UPDATE detail SET cid='gh:oceans20737/collatz_jacobsthal_3j5'")  # the old, shared spelling
    assert webindex.duplicate_cids(db) == ["gh:oceans20737/collatz_jacobsthal_3j5"]
    db.close()


def test_merged_copies_are_counted_in_log_and_meta(tmp_path):
    """31 Dec outside check: the sqlite had 299 fewer rows than the jsonl. All 299 were works-table merges (a ccc card, a
    stub, a fringe copy folded into one card); the build now says so in its log and meta, and every folded id still resolves."""
    snap = snapshot(tmp_path, [CARD, PAPER, STUB, WW_CARD, CITER])
    works_table(tmp_path, [
        {"id": "work:t", "title": "x", "n_members": 2, "members": [{"id": "corpus:terras"}, {"id": "ccc:Terras1976"}]},
        {"id": "work:w", "title": "x", "n_members": 2, "members": [{"id": "ccc:Lagarias2006"}, {"id": "missing:openalex:W9"}]},
    ])  # fmt: skip
    said: list[str] = []
    webindex.build(snap, tmp_path / "w", log=said.append)
    assert any("2 snapshot records are copies of a work" in m for m in said)
    with contextlib.closing(sqlite3.connect(tmp_path / "w" / webindex.DB_NAME)) as db:
        meta = dict(db.execute("SELECT k, v FROM meta"))
        n = db.execute("SELECT count(*) FROM card").fetchone()[0]
        assert meta["merged_copies"] == "2" and int(meta["records"]) == n == 5 - 2
        folded = [x for (e,) in db.execute("SELECT extra FROM detail") for x in json.loads(e or "{}").get("merged_from", [])]
        assert {"ccc:Terras1976", "missing:openalex:W9"} <= set(folded)
