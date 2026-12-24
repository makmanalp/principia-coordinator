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
        ],
        "detail": ["rid", "cid", "body", "authors", "ids", "tags", "extra", "external"],
        "ids": ["value", "scheme", "rid"],
        "outl": ["rid", "rel", "other"],
        "inl": ["rid", "rel", "other"],
        "related": ["rid", "n", "other"],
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
    assert db.execute(
        "SELECT n, other FROM related WHERE rid=?", (rid["corpus"],)
    ).fetchall() == [(0, rid["stacks"])]
    external = json.loads(
        db.execute(
            "SELECT external FROM detail WHERE rid=?", (rid["notes"],)
        ).fetchone()[0]
    )
    assert external == [["mentions", "doi:10.9999/absent"]]
    assert [c["source"] for c in boot["top"]] == ["corpus"] and boot["newest"][0][
        "source"
    ] == "notes"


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
        "  ids: ['10.4064/aa-30', 'https://arxiv.org/abs/2103.04561v2', 'odd_reaches_one', 'PhaseSwitch', 'Terras'].map(q.idKeys),\n"
        "  range: q.rangeSql([{key:'a',lo:1,hi:5,n:5},{key:'b',lo:6,hi:-1,n:0}], new Set(['a','b']))}));\n"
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
    # every operator of FTS5 arrives as a quoted string; bare punctuation is dropped
    assert out["terms"] == [
        '"terras"',
        '"and"',
        '"parity vector"',
        '"near*"',
        '"title:x"',
    ]
    assert out["ids"] == [
        ["10.4064/aa-30"],
        ["2103.04561"],
        ["odd_reaches_one"],
        ["phaseswitch"],
        [],
    ]
    assert out["range"] == "(rowid BETWEEN 1 AND 5)"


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
