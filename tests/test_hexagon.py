"""Hexagon as a corpus fresh source (principia/hexagon.py, fresh.py, merge dedupe, aliases). Offline fixture only."""

from __future__ import annotations

import importlib.util
import json
import sqlite3
import sys
from pathlib import Path
from typing import Any

from principia import corpus, hexagon, id_aliases, unified

ROOT = Path(__file__).resolve().parent.parent
FIXTURE = json.loads((ROOT / "tests/fixtures/hexagon_works.json").read_text())
PAPER = FIXTURE["works"][0]["title"]
SUPPLEMENT = f"{PAPER} — Lean proof supplement"


def _fresh() -> Any:
    spec = importlib.util.spec_from_file_location(
        "fresh_hex", ROOT / "work/corpus/fresh.py"
    )
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    sys.modules["fresh_hex"] = mod
    spec.loader.exec_module(mod)
    return mod


def test_candidate_keeps_labels_and_links() -> None:
    c = hexagon.candidate(FIXTURE["works"][0])
    assert c["id"] == "hexagon:2612.90001" and c["year"] == 2026
    assert c["url"] == "https://hexagonmath.org/2612.90001"
    assert c["authors"] == ["Ada Example"] and c["venue"].endswith("unreviewed")
    assert c["provenance"] == (
        "authorship=no-human-author-claimed, human-understanding=all, tools=Lean, Codex"
    )
    assert c["links"] == ["10.5281/zenodo.900001", "github.com/someone/collatz-bounds"]


def test_fresh_source_takes_collatz_works_since_date_despite_supplement(
    monkeypatch: Any,
) -> None:
    fresh = _fresh()
    urls: list[str] = []

    def fake(src: Any, url: str, pace: float = 0, headers: Any = None) -> bytes:
        urls.append(url)
        src.calls += 1
        return json.dumps(FIXTURE).encode()

    monkeypatch.setattr(fresh, "fetch", fake)
    known = fresh.Known()
    known.add(doi="10.5281/zenodo.900001", title=SUPPLEMENT)  # the miss of 21 Dec
    col = fresh.Collector(known, 2025, "2026-12-01")
    src = fresh.Src("hex")
    fresh.run_hex(col, src)
    # not the older paper, not the non-Collatz one whose abstract says 3n+1
    assert list(col.C) == ["hexagon:2612.90001"]
    assert src.status == "ok" and src.hits == 1
    assert len(urls) == len(hexagon.QUERIES)


def test_known_paper_or_alias_is_not_added_twice() -> None:
    fresh = _fresh()
    c = hexagon.candidate(FIXTURE["works"][0])
    known = fresh.Known()
    known.add(title=PAPER)
    assert known.has(c)
    other = fresh.Known()
    other.hex.add("2612.90001")
    assert other.has(c)


def test_supplement_titles() -> None:
    for title in (SUPPLEMENT, f"Verification scripts for {PAPER}"):
        assert hexagon.supplement_base(title) == PAPER
    assert hexagon.supplement_base(PAPER) is None
    assert (
        hexagon.supplement_base("Lean formalization of the Collatz conjecture") is None
    )


def _record(key: str, cite: str, doi: str = "") -> dict[str, Any]:
    return {"key": key, "citation": cite, "ids": {"doi": doi} if doi else {}}


def test_alias_rows_join_paper_supplement_and_copies() -> None:
    works = FIXTURE["works"]
    records = [
        _record("hexagon:2612.90001", f"Ada Example (2026) {PAPER}. Hexagon preprint"),
        _record(
            "W1",
            f"Ada Example (2026) {SUPPLEMENT}. Zenodo",
            "10.5281/zenodo.900002",
        ),
        _record("W2", "Cy Example (2026) An older Collatz paper. Zenodo"),
        _record("W3", "Somebody Else (2026) An older Collatz paper. Zenodo"),
    ]
    rows = hexagon.alias_rows(records, works)
    assert ("doi", "10.5281/zenodo.900002", "hexagon:2612.90001") in rows
    assert ("doi", "10.5281/zenodo.900001", "hexagon:2612.90001") in rows
    assert [r for r in rows if r[1] == "2610.90003"] == [
        ("hexagon", "2610.90003", "W2")
    ]


def test_hexagon_id_resolves_without_a_table_row(tmp_path: Path) -> None:
    got = id_aliases.keys_for(
        "hexagon", "2612.90001", direct=False, path=tmp_path / "none.tsv"
    )
    assert got == ["hexagon:2612.90001"]


def test_paper_heads_its_supplement() -> None:
    db = sqlite3.connect(":memory:")
    db.row_factory = sqlite3.Row

    def row(title: str) -> sqlite3.Row:
        return db.execute(
            "SELECT 'work' AS kind, 'corpus' AS source, ? AS title, ? AS id",
            (f"Ada Example (2026) {title}. Zenodo", title),
        ).fetchone()

    ix = object.__new__(unified.Index)
    assert ix.heads(row(PAPER), dict(row(SUPPLEMENT)))
    assert not ix.heads(row(SUPPLEMENT), dict(row(PAPER)))
    db.close()


def test_corpus_link_prefers_the_record_url() -> None:
    r = {"key": "hexagon:1", "url": "https://hexagonmath.org/1", "ids": {}}
    assert corpus.link(r) == "https://hexagonmath.org/1"


def test_merge_keeps_a_paper_beside_its_supplement(
    tmp_path: Path, monkeypatch: Any
) -> None:
    (tmp_path / "snow.json").write_text(
        json.dumps({"nodes": {"W1": {"title": SUPPLEMENT}}, "edges": [], "done": []})
    )
    cand = hexagon.candidate(FIXTURE["works"][0])
    (tmp_path / "fresh.json").write_text(json.dumps({cand["id"]: cand}))
    monkeypatch.setattr(
        sys,
        "argv",
        ["merge_fresh", str(tmp_path / "fresh.json"), str(tmp_path / "snow.json")],
    )
    monkeypatch.syspath_prepend(str(ROOT / "work/corpus"))
    spec = importlib.util.spec_from_file_location(
        "merge_hex", ROOT / "work/corpus/merge_fresh.py"
    )
    assert spec and spec.loader
    spec.loader.exec_module(importlib.util.module_from_spec(spec))
    node = json.loads((tmp_path / "snow.json").read_text())["nodes"][cand["id"]]
    assert node["unreviewed"] and node["provenance"].startswith("authorship=")


def test_slow_sources_get_a_longer_budget() -> None:
    fresh = _fresh()
    assert fresh.budget_for("zenodo") > fresh.budget_for("crossref") == 90
    assert fresh.budget_for("osf") > 90
    assert fresh.budget_for("zenodo", 0.3) == 0.3
