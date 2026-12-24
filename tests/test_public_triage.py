"""Local triage state (work/corpus/triage.json) never reaches a public artifact (#561): build each one from fake data
with every triage state set and look for the keys, values, label and private note."""

import gzip
import importlib.util
import json
import shutil
import sqlite3
from contextlib import closing
from pathlib import Path

from principia import atom_feed, unified as U, unified_export as X, unified_hf, webindex
from principia.litsrc.base import record

ROOT = Path(__file__).resolve().parents[1]
NOTE_TEXT = "PRIVATE-TRIAGE-NOTE"
STATES = {
    "Woff": "offtopic",
    "Wnew": "untriaged",
    "Wclaim": "claims-proof",
    "Wdone": "done",
}
FORBIDDEN = ("triage", "off-topic", "offtopic", "claims-proof", NOTE_TEXT.lower())


def _no_leak(text: str) -> None:
    low = text.lower()
    assert [w for w in FORBIDDEN if w in low] == []


def _corpus_rec(key: str, i: int) -> dict:
    return record(
        "corpus",
        key,
        "work",
        "paper",
        trust="refereed",
        date="2001",
        title=f"A. Author (2001) Stopping times of the Collatz map, part {i}. J. Number Theory",
        text="We study the Collatz map and its stopping times.",
        extra={"doi": f"10.1234/{key}"},
    )


def _triaged_index(tmp_path: Path, monkeypatch) -> Path:
    """An index built by the real signals code with a fake triage store and paper table; Wclaim has a same_as twin."""
    monkeypatch.setenv("PRINCIPIA_UNIFIED_WORK", str(tmp_path / "work"))
    (tmp_path / "work").mkdir()
    b = U.Builder(tmp_path / "local.sqlite", log=lambda m: None)
    b._triage = {k: {"state": s, "note": NOTE_TEXT} for k, s in STATES.items()}
    row = {
        "tier": "A",
        "pagerank": "0.1",
        "in_corpus_cited_by": "1",
        "in_corpus_cited_by_others": "1",
        "in_corpus_cites": "1",
    }
    b._papers = ({k: row for k in STATES}, 1.0)
    for i, key in enumerate(STATES):
        rec = _corpus_rec(key, i)
        rec["ids"] = {"doi": [f"10.1234/{key.lower()}"]}
        b.insert(rec)
    twin = record(
        "md",
        "twin",
        "work",
        "paper",
        trust="curated",
        title="A twin copy of the fourth listing",
        text="",
    )
    twin["ids"] = {"doi": ["10.1234/wclaim"]}
    b.insert(twin)
    b.regroup()
    local = {
        r[0]: json.loads(r[1] or "{}")
        for r in b.db.execute("SELECT id, signals FROM records")
    }
    b.close()
    # local search keeps using triage
    assert (
        local["corpus:Woff"]["triage"] == "offtopic"
        and "triaged off-topic" in local["corpus:Woff"]["red_flags"]
    )
    assert (
        local["corpus:Wclaim"]["claims_full_proof"] and local["md:twin"]["grp_claims"]
    )
    return tmp_path / "local.sqlite"


def test_snapshot_hf_and_web_index_carry_no_triage(tmp_path, monkeypatch):
    db = _triaged_index(tmp_path, monkeypatch)
    blob = tmp_path / "pub" / X.BLOB
    X.export(blob, db, log=lambda m: None)
    with gzip.open(blob, "rt") as f:
        lines = f.read()
    _no_leak(lines)
    _no_leak(X.manifest_path(blob).read_text())
    recs = {r["id"]: r for r in map(json.loads, lines.splitlines())}
    claim, twin, done = recs["corpus:Wclaim"], recs["md:twin"], recs["corpus:Wdone"]
    # what triage derived is redone without it: claim flag, tier, group claim and the quality penalties
    assert not claim["signals"]["claims_full_proof"] and claim["signals"]["tier"] == "A"
    assert "claims full proof" not in claim["signals"].get("red_flags", [])
    assert "grp_claims" not in twin["signals"] and twin["quality"] == claim["quality"]
    assert (
        recs["corpus:Woff"]["quality"]
        == recs["corpus:Wnew"]["quality"]
        == done["quality"]
    )
    for snap in (
        str(blob),
        None,
    ):  # from the published blob, and straight from the local index
        hf = tmp_path / ("hf-blob" if snap else "hf-index")
        unified_hf.export_hf(hf, snap, db, log=lambda m: None)
        for p in sorted((hf / "data").glob("*.jsonl")):
            _no_leak(p.read_text())
        _no_leak((hf / "croissant.json").read_text())
    webindex.build(blob, tmp_path / "web", log=lambda m: None)
    _no_leak((tmp_path / "web" / webindex.BOOTSTRAP).read_text())
    with closing(sqlite3.connect(tmp_path / "web" / webindex.DB_NAME)) as web:
        _no_leak("\n".join(web.iterdump()))


def test_scan_refuses_a_snapshot_that_carries_triage(tmp_path):
    p = tmp_path / X.BLOB
    for sig in ({"triage": "untriaged"}, {"red_flags": ["triaged off-topic"]}):
        with gzip.open(p, "wt") as f:
            f.write(
                json.dumps(
                    {
                        "id": "corpus:W1",
                        "source": "corpus",
                        "kind": "work",
                        "signals": sig,
                    }
                )
                + "\n"
            )
        assert any("triage" in line for line in X.scan(p))


def test_paper_tables_and_feed_carry_no_triage(tmp_path, monkeypatch):
    cor = tmp_path / "corpus"
    cor.mkdir()
    rows = [
        {
            "key": k,
            "citation": f"A. Author (2026) Collatz map study {i}. J. Tests",
            "year": 2026,
            "ids": {"doi": f"10.1234/{k}"},
            "abstract": "We study the Collatz map.",
        }
        for i, k in enumerate(STATES)
    ]
    (cor / "INDEX.jsonl").write_text("".join(json.dumps(r) + "\n" for r in rows))
    (cor / "graph.tsv").write_text("from\tto\trelation\n")
    store = {
        k: {"state": s, "note": NOTE_TEXT, "first_seen": "2026-12-20"}
        for k, s in STATES.items()
    }
    (cor / "triage.json").write_text(json.dumps(store))
    shutil.copy(ROOT / "work" / "corpus" / "build_public.py", cor / "build_public.py")
    spec = importlib.util.spec_from_file_location(
        "build_public_fake", cor / "build_public.py"
    )
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    mod.main()
    _no_leak((cor / "papers.tsv").read_text())
    _no_leak((cor / "index_public.jsonl").read_text())
    atom_feed.build(cor, tmp_path / "log", tmp_path / "atom.xml")
    feed = (tmp_path / "atom.xml").read_text()
    assert "Collatz map study" in feed
    _no_leak(feed)
