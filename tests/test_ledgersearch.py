"""`lit local` returns the file of a landed Lean ledger name (#453)."""

import json
from pathlib import Path

import pytest

from principia import leanfiles, ledgersearch, unified

FILES = {
    "Collatz/Community/Ledger/Neg41PhaseSwitchAllHeights.lean": "theorem x : True := trivial\n",
    "Collatz/Ledger/Neg41PhaseSwitchAllHeights.lean": "theorem x : True := trivial\n",
    "Collatz/Community/Ledger/OddStartsReachOne27155.lean": (
        "namespace Collatz\n/-- doc -/\n@[simp] theorem odd_reaches_one : True := trivial\n"
    ),
    "Collatz/Community/Ledger/Unfetched.lean": "",
}


@pytest.fixture
def ledger(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(leanfiles, "cache_dir", lambda: tmp_path)
    entries = [
        {"path": p, "sha": f"sha{i}", "size": 1, "sorries": 0, "updated_at": None}
        for i, p in enumerate(FILES)
    ]
    (tmp_path / "index.json").write_text(json.dumps({"files": entries}))
    (tmp_path / "files").mkdir()
    for e, body in zip(entries, FILES.values(), strict=True):
        if body:
            leanfiles.local_path(e).write_text(body)


def titles(q: str, filters: dict[str, str] | None = None) -> list[str]:
    return [h["title"] for h in ledgersearch.search(q, filters)]


@pytest.mark.usefixtures("ledger")
def test_names() -> None:
    stem = "Neg41PhaseSwitchAllHeights"
    hits = ledgersearch.search(stem, {"kind": "formal"})
    assert [h["title"] for h in hits] == [stem]  # both ledger roots: one hit
    assert hits[0]["id"].startswith("ledger:Collatz/Community/")
    assert titles("theorem OddStartsReachOne27155 in Lean") == [
        "OddStartsReachOne27155"
    ]
    assert titles("odd_reaches_one") == ["OddStartsReachOne27155: odd_reaches_one"]
    assert titles("PhaseSwitchAll") == [stem]  # part of a file name
    assert titles("density bounds for the 3x+1 problem") == []
    assert titles(stem, {"kind": "work"}) == []
    assert titles(stem, {"source": "fc"}) == []
    assert titles(stem, {"status": "open"}) == []


@pytest.mark.usefixtures("ledger")
def test_lit_local_lists_it(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(unified.Builder, "records_of", lambda self, name: [])
    db = tmp_path / "u.sqlite"
    unified.build(db, only=["reservoir"], log=lambda *a: None)
    hits, ran, _, _ = unified.local_search(
        "OddStartsReachOne27155", filters={"kind": "formal"}, path=db
    )
    assert [h["title"] for h in hits] == ["OddStartsReachOne27155"]
    assert ran["ledger"] == 1
