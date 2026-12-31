"""End-to-end canary for the public/private line (31 Dec review, handover blocker 5).

A marker string is planted in every kind of private input the index reads: a library text.txt (paper full text), a note
body past its lead, an extracted statement, a local triage state, and a file under work/private/. The real pipeline then
runs: index build (sync_source, corpus_bodies, sync_work) -> snapshot export (jsonl + works/concepts sidecars + manifest)
-> Hugging Face staging folder (unified_hf) -> Farmhand's SQLite + bootstrap (webindex). The marker must appear in none of
the outputs, decompressed or not, while the public parts of the same records do ship (so the test cannot pass by
exporting nothing).
"""

from __future__ import annotations

import gzip
import json
import sqlite3
from pathlib import Path
from typing import Any

import pytest

from principia import hf_upload
from principia import unified as U
from principia import unified_export as X
from principia.litsrc.base import record

MARK = (
    "QZXV" + "CANARY" + "7731"
)  # built here so a grep of the repo for the marker finds only outputs


def _corpus_recs() -> list[dict[str, Any]]:
    paper = record(
        "corpus",
        "W77",
        "work",
        "paper",
        trust="refereed",
        date="1990",
        title="A public title about stopping times",
        text="A public abstract about stopping times.",
        extra={"library_key": "canary1990"},
    )
    stmt = record(
        "corpus",
        "W77#2",
        "statement",
        "theorem",
        title="Theorem 2",
        text=f"Every orbit {MARK} descends.",
        links=[("part_of", "corpus:W77")],
        local_only=True,
    )
    return [paper, stmt]


def _note() -> dict[str, Any]:
    note = record(
        "notes",
        "n-77aa77aa77",
        "internal",
        "note",
        trust="unreviewed",
        title="A public note title",
        text=f"First sentence is public. Second one too. The rest carries {MARK} and never ships.",
        authors=["someone"],
        local_only=True,
        extra={"channel": "findings"},
    )
    note["ids"] = {"principia": ["n-77aa77aa77"]}
    return note


def _files(root: Path) -> list[Path]:
    return [p for p in root.rglob("*") if p.is_file()]


def _hits(path: Path) -> list[str]:
    """Where the marker occurs in one output file: raw bytes, gzip content, and every SQLite text/blob cell."""
    raw = path.read_bytes()
    out = []
    if MARK.encode() in raw:
        out.append(f"{path.name}: raw bytes")
    if raw[:2] == b"\x1f\x8b" and MARK.encode() in gzip.decompress(raw):
        out.append(f"{path.name}: gzip content")
    if raw[:16] == b"SQLite format 3\x00":
        db = sqlite3.connect(f"file:{path}?mode=ro", uri=True)
        try:
            tables = [
                r[0]
                for r in db.execute("SELECT name FROM sqlite_master WHERE type='table'")
            ]
            for t in tables:
                for row in db.execute(f'SELECT * FROM "{t}"'):
                    for v in row:
                        b = (
                            v.encode()
                            if isinstance(v, str)
                            else v
                            if isinstance(v, bytes)
                            else b""
                        )
                        if MARK.encode() in b or (
                            b[:2] == b"\x1f\x8b" and MARK.encode() in gzip.decompress(b)
                        ):
                            out.append(f"{path.name}: table {t}")
        finally:
            db.close()
    return out


@pytest.fixture
def pipeline(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> dict[str, Path]:
    lib = tmp_path / "library"
    (lib / "canary1990").mkdir(parents=True)
    (lib / "canary1990" / "text.txt").write_text(
        f"Full text of the paper. Section 1. {MARK} appears in the body.\n"
    )
    work = tmp_path / "work"
    (work / "abc-map").mkdir(parents=True)
    (work / "abc-map" / "NOTE.md").write_text("# abc map\n\nA public memo.\n")
    (work / "private" / "plan").mkdir(parents=True)
    (work / "private" / "plan" / "NOTE.md").write_text(
        f"# plan\n\n{MARK}\n"
    )  # an innocent name: only the folder says private
    monkeypatch.setenv("PRINCIPIA_CORPUS_LIBRARY", str(lib))
    monkeypatch.setenv("PRINCIPIA_UNIFIED_WORK", str(work))
    monkeypatch.setenv("PRINCIPIA_SNAPSHOT_DIR", str(tmp_path / "cache"))
    monkeypatch.setattr(X, "_STATE", {})
    db = tmp_path / "full.sqlite"
    b = U.Builder(db, log=lambda m: None)
    b._triage = {
        "W77": {"state": MARK, "note": MARK}
    }  # local triage state (work/corpus/triage.json)
    recs = _corpus_recs()
    monkeypatch.setattr(b, "records_of", lambda name: recs if name == "corpus" else [])
    b.sync_source("corpus", force=True)
    b.insert(_note())
    b.sync_work()
    b.regroup()
    b.close()
    out = tmp_path / "export"
    blob = out / X.BLOB
    X.export(blob, db, log=lambda m: None)
    staging = tmp_path / "hf-staging"
    hf_upload.stage(out, staging)
    return {"db": db, "out": out, "staging": staging, "work": work}


def test_the_marker_was_really_planted_in_the_private_index(
    pipeline: dict[str, Path],
) -> None:
    """Guard against a vacuous pass: the private index does hold the marker in body, statement, note and triage."""
    db = sqlite3.connect(pipeline["db"])
    where = set()
    try:
        for (t,) in db.execute(
            "SELECT name FROM sqlite_master WHERE type='table'"
        ).fetchall():
            try:
                rows = db.execute(f'SELECT * FROM "{t}"').fetchall()
            except sqlite3.Error:
                continue
            for row in rows:
                if any(MARK in str(v) for v in row):
                    where.add(
                        (
                            t,
                            next(
                                (
                                    str(v)
                                    for v in row
                                    if isinstance(v, str) and ":" in v
                                ),
                                str(row[0]),
                            )[:60],
                        )
                    )
    finally:
        db.close()
    ids = {k for t, k in where if t == "records"}
    assert {
        "corpus:W77",
        "corpus:W77#2",
        "notes:n-77aa77aa77",
        "work:private/plan/NOTE.md",
    } <= ids, where  # triage, statement, note, memo
    db = sqlite3.connect(pipeline["db"])
    try:  # the library text.txt: chunked into the contentless `body` FTS table, so found by search, not by a dump
        hit = db.execute(
            "SELECT c.rid FROM body JOIN chunks c ON c.rowid = body.rowid WHERE body MATCH ?",
            (MARK,),
        ).fetchall()
    finally:
        db.close()
    assert hit == [("corpus:W77",)], (
        "the library text.txt no longer reaches the index: the canary would pass vacuously"
    )
    assert any(
        p.name == "NOTE.md" and "private" in p.parts for p in _files(pipeline["work"])
    )


def test_marker_reaches_no_public_output(pipeline: dict[str, Path]) -> None:
    outputs = _files(pipeline["out"]) + _files(pipeline["staging"])
    names = {p.name for p in outputs}
    assert {X.BLOB, X.MANIFEST, "unified_public.sqlite", "bootstrap.json"} <= names
    assert any(p.suffix == ".jsonl" for p in outputs)  # the HF per-source files
    hits = [h for p in outputs for h in _hits(p)]
    assert hits == []
    recs = {r["id"]: r for r in X.read_records(str(pipeline["out"] / X.BLOB))}
    assert (
        recs["corpus:W77"]["text"] == "A public abstract about stopping times."
    )  # public parts still ship
    assert recs["notes:n-77aa77aa77"]["lead"].startswith("First sentence is public.")
    assert "work:abc-map/NOTE.md" in recs and not [
        r for r in recs if r.startswith("work:private/")
    ]
    man = json.loads((pipeline["out"] / X.MANIFEST).read_text())
    assert set(man["sources"]) <= set(X.LICENCES)
