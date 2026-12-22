"""Library-only papers reach the unified index (#461)."""

from pathlib import Path

import pytest

from principia import libindex, unified
from principia.litsrc.base import record

SUMMARY = "# k\n\nWeblike. Zorblat bounds for frobnicated windows.\n"


def entry(lib: Path, key: str, cite: str, summary: str = SUMMARY) -> None:
    (lib / key).mkdir(parents=True)
    (lib / key / "summary.md").write_text(summary)
    (lib / key / "text.txt").write_text("PRIVATEFULLTEXT")
    with open(lib / "INDEX.md", "a") as f:
        f.write(f"| {key} | {cite} | yes | stub |\n")


def test_library_only_papers(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    lib = tmp_path / "library"
    entry(lib, "web-manuscript", "A. Author, Zorblat windows manuscript (2026)")
    entry(
        lib,
        "unread",
        "B. Author, Unread quuxification notes",
        "# unread\n\n(stub: no summary yet. seeds)\n",
    )
    entry(lib, "linked", "C. Author, Linked paper")
    entry(lib, "arxiv-2501.00001", "D. Author, Held by arXiv id")
    entry(lib, "by-title", "E. Author (2020). On the periodicity of generalised maps.")
    entry(lib, "rstation-1-x", "rStation post")
    monkeypatch.setenv("PRINCIPIA_CORPUS_LIBRARY", str(lib))
    b = unified.Builder(tmp_path / "u.sqlite", log=lambda _m: None)
    held = record(
        "ccc",
        "x",
        "work",
        "paper",
        title="Some other title",
        extra={"library_key": "linked"},
    )
    by_id = record("ccc", "y", "work", "paper", title="Another title entirely")
    by_id["ids"] = {"arxiv": ["2501.00001"]}
    titled = record(
        "ccc", "z", "work", "paper", title="On the periodicity of generalised maps"
    )
    for r in (held, by_id, titled):
        b.insert(r)
    got = {r["id"]: r for r in libindex.records(b.db)}
    assert set(got) == {"library:web-manuscript", "library:unread"}
    assert got["library:web-manuscript"]["local_only"]
    assert got["library:unread"]["text"] == ""
    assert "PRIVATEFULLTEXT" not in str(got)
    b.sync_source("library")
    b.db.commit()
    b.close()
    with unified.Index(tmp_path / "u.sqlite") as ix:
        hits = ix.search("zorblat frobnicated windows", 3)
    assert [h["id"] for h in hits] == ["library:web-manuscript"]
