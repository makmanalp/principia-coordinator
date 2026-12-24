"""principia/lean_attached.py: Lean in GitHub repos and arXiv ancillary listings, read as data (fakes, no network)."""

import json
from pathlib import Path
from typing import Any

from principia import lean_attached as la
from principia import zenodo_lean

TREE = {
    "tree": [
        {"type": "blob", "path": "lakefile.toml", "size": 50, "mode": "100644"},
        {"type": "blob", "path": "Collatz/Cycles.lean", "size": 120, "mode": "100644"},
        {
            "type": "blob",
            "path": "Collatz/Big.lean",
            "size": la.MAX_BYTES + 1,
            "mode": "100644",
        },
        {
            "type": "blob",
            "path": ".lake/packages/mathlib/Mathlib/X.lean",
            "size": 10,
            "mode": "100644",
        },
        {
            "type": "blob",
            "path": "lake-packages/std/Y.lean",
            "size": 10,
            "mode": "100644",
        },
        {"type": "blob", "path": "README.md", "size": 10, "mode": "100644"},
    ]
}
SRC = b"theorem no_cycle_below_bound : True := trivial\nlemma helper_step_count : True := trivial\n"


def fake_call(args: list[str]) -> str:
    assert args[1] == "repos/o/r/git/trees/HEAD?recursive=1"
    return json.dumps(TREE)


def test_github_entry_lists_lean_and_reads_names_only() -> None:
    got: list[str] = []

    def get(url: str) -> bytes:
        got.append(url)
        return SRC

    e = la.github_entry("o/r", fake_call, get, "2026-12-24", sleep=lambda s: None)
    assert e["files"] == [
        "Collatz/Cycles.lean",
        "Collatz/Big.lean",
    ]  # vendored trees left out
    assert (
        e["lakefile"] is True
        and e["source"] == "github"
        and e["link"] == "https://github.com/o/r"
    )
    assert e["decls"] == {
        "no_cycle_below_bound": "Collatz/Cycles.lean",
        "helper_step_count": "Collatz/Cycles.lean",
    }
    assert got == [
        "https://raw.githubusercontent.com/o/r/HEAD/Collatz/Cycles.lean"
    ]  # the big file is listed, not read


def test_arxiv_abs_page_lists_ancillary_lean_by_name() -> None:
    html = (
        '<a href="/src/2601.00001v2/anc/Cycles.lean">Cycles.lean</a>'
        '<a href="/src/2601.00001v2/anc/data.csv">data.csv</a>'
        '<a href="/src/2601.00001v2/anc/proof/Main.lean">Main.lean</a>'
    )
    e = la.arxiv_entry("2601.00001", lambda url: html.encode(), "2026-12-24")
    assert e["files"] == ["Cycles.lean", "Main.lean"] and e["decls"] == {}


def test_scan_store_and_card_line(tmp_path: Path) -> None:
    path = tmp_path / "lean_attached.json"
    done, lean, failed = la.scan(
        ["github:o/r", "arxiv:2601.00002"],
        path,
        call=fake_call,
        get=lambda url: b"no ancillary files" if "arxiv" in url else SRC,
        today="2026-12-24",
        sleep=lambda s: None,
    )
    assert (done, lean, failed) == (2, 1, 0)
    store = la.load(path)
    hit: dict[str, Any] = {
        "id": "github:o/r/README.md",
        "source": "github",
        "url": "https://github.com/o/r/blob/HEAD/README.md",
    }
    line = la.card_line(hit, store)
    assert (
        line.startswith("comes with Lean: Cycles.lean, Big.lean, lakefile")
        and "GitHub repo" in line
    )
    assert (
        la.card_line({"id": "corpus:W1", "ids": {"arxiv": ["2601.00002"]}}, store) == ""
    )
    assert la.has_lean({"id": "x", "ids": {"github": ["o/r"]}}, store)


def test_predicate_covers_zenodo_github_and_arxiv() -> None:
    zstore: zenodo_lean.Store = {
        "5555": {"checked": "d", "files": ["A.lean"], "decls": {}}
    }
    store = {
        "github:o/r": {"checked": "d", "files": ["B.lean"], "decls": {}},
        "arxiv:2601.00003": {"checked": "d", "files": ["C.lean"], "decls": {}},
        "github:o/empty": {"checked": "d", "files": [], "decls": {}},
    }
    has = la.predicate(store, zstore)
    assert has(
        {
            "id": "corpus:doi:10.5281/zenodo.5555",
            "ids": {"doi": ["10.5281/zenodo.5555"]},
        }
    )
    assert has(
        {
            "id": "github:o/r/paper/main.pdf",
            "source": "github",
            "extra": {"repo": "o/r"},
        }
    )
    assert has({"id": "corpus:W3", "ids": {"arxiv": ["2601.00003"]}})
    assert not has(
        {
            "id": "github:o/empty/README.md",
            "source": "github",
            "extra": {"repo": "o/empty"},
        }
    )
    assert not has({"id": "corpus:W4", "ids": {"doi": ["10.1000/x"]}})


def test_export_sets_has_lean_and_passes_the_privacy_scan(
    tmp_path: Path, monkeypatch: Any
) -> None:
    import gzip

    from principia import paths, unified, unified_export
    from principia.litsrc.base import record

    store = {
        "github:o/r": {
            "checked": "d",
            "files": ["B.lean"],
            "decls": {"secret_decl_name": "B.lean"},
        }
    }
    p = paths.data_path("lean_attached")
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(store))
    db = tmp_path / "u.sqlite"
    b = unified.Builder(db, log=lambda m: None)
    b.insert(
        record(
            "github",
            "o/r/README.md",
            "work",
            "repo-doc",
            trust="unreviewed",
            title="Readme",
            text="x",
            url="https://github.com/o/r/blob/HEAD/README.md",
            authors=["o"],
            extra={"repo": "o/r"},
        )
    )
    b.insert(
        record(
            "github",
            "o/s/README.md",
            "work",
            "repo-doc",
            trust="unreviewed",
            title="Other",
            text="x",
            url="https://github.com/o/s/blob/HEAD/README.md",
            authors=["o"],
            extra={"repo": "o/s"},
        )
    )
    b.stats = b.regroup()
    b.close()
    out = tmp_path / unified_export.BLOB
    unified_export.export(out, db, log=lambda m: None)
    rows = {
        r["id"]: r
        for r in map(
            json.loads, gzip.decompress(out.read_bytes()).decode().splitlines()
        )
    }
    assert rows["github:o/r/README.md"]["extra"]["has_lean"] is True
    assert "has_lean" not in rows["github:o/s/README.md"].get("extra", {})
    assert "secret_decl_name" not in json.dumps(rows) and not unified_export.scan(out)


def test_a_second_run_does_not_drop_the_first_runs_entries(tmp_path: Path) -> None:
    """Found in use (24 Dec): a --github and an --arxiv backfill at once each saved its whole in-memory copy."""
    path = tmp_path / "lean_attached.json"
    path.write_text(
        json.dumps({"github:o/r": {"checked": "d", "files": ["B.lean"], "decls": {}}})
    )
    stale = la.load(path)  # what a run started earlier holds

    def get(url: str) -> bytes:
        # meanwhile another run adds an entry
        cur = json.loads(path.read_text())
        cur["github:x/y"] = {"checked": "d", "files": ["Y.lean"], "decls": {}}
        path.write_text(json.dumps(cur))
        return b"no ancillary files"

    assert (
        stale
        and la.scan(
            ["arxiv:2601.00009"], path, get=get, today="d", sleep=lambda s: None
        )[0]
        == 1
    )
    assert set(json.loads(path.read_text())) == {
        "github:o/r",
        "github:x/y",
        "arxiv:2601.00009",
    }
