"""ghdocs: which docs are fetched, the queue, records and their statement children, export. Recorded shapes, no network."""

import gzip
import json
from pathlib import Path
from typing import Any

import pytest
from principia import ghdocs, unified, unified_export

DOC = """# 24. Height-Slice Local Complexity

About Collatz cycles.

1. **Theorem 24.1 (Height-Slice Complexity Law):** every cycle word has at least 2L distinct blocks of length L.

## 2. Lemma 1 — slices

The number of slices of one excursion is bounded by the height of the excursion.
"""


def blob(path: str, size: int = 100, mode: str = "100644") -> dict[str, Any]:
    return {"type": "blob", "path": path, "size": size, "mode": mode}


TREE = {
    "tree": [
        blob("README.md"),
        blob("LICENSE.md"),
        blob("docs/24-slices.md"),
        blob("paper/main.tex"),
        blob("src/code.py"),
        blob("lean/.lake/packages/x/README.md"),
        blob("node_modules/a/README.md"),
        blob("docs/huge.md", ghdocs.MAX_FILE_BYTES + 1),
        blob("docs/../escape.md"),
        blob("docs/link.md", mode="120000"),
        blob("paper/preprint.pdf", 5_000_000),
        blob("paper/scan.pdf", ghdocs.MAX_PDF_BYTES + 1),
    ]
}


def call(args: list[str]) -> str:
    if "trees" in args[1]:
        return json.dumps(TREE)
    return json.dumps({"pushed_at": "2026-12-10T00:00:00Z"})


def get(url: str) -> bytes:
    return (DOC if url.endswith("24-slices.md") else "# Readme\n\ncollatz").encode()


def test_select_docs_only() -> None:
    assert ghdocs.select(TREE) == [
        "README.md",
        "docs/24-slices.md",
        "paper/main.tex",
        "paper/preprint.pdf",
    ]


def test_seed_is_fetched_without_being_polled(tmp_path: Path) -> None:
    res = ghdocs.sync(
        call=call, get=get, base=tmp_path, seen={}, seed_names=["o/collatz-x"]
    )
    assert (res["repos"], res["docs"], res["left"]) == (
        1,
        3,
        0,
    )  # the unreadable PDF is left out
    assert ghdocs.queue({}, ["o/collatz-x"], tmp_path) == []


def test_queue_by_score_and_change(tmp_path: Path) -> None:
    seen = {
        "o/low": {"pushed_at": "a", "score": 1.0, "doc_files": 3},
        "o/mid": {"pushed_at": "a", "score": 20.0, "doc_files": 3},
        "o/top": {"pushed_at": "a", "score": 40.0, "doc_files": 3},
        "o/bare": {"pushed_at": "a", "score": 40.0, "doc_files": 0},
    }
    assert [n for n, _ in ghdocs.queue(seen, [], tmp_path)] == ["o/top", "o/mid"]


def test_records_statements_and_export(tmp_path: Path) -> None:
    ghdocs.sync(call=call, get=get, base=tmp_path, seen={}, seed_names=["o/collatz-x"])
    recs = {r["id"]: r for r in ghdocs.records(tmp_path)}
    doc = recs["github:o/collatz-x/docs/24-slices.md"]
    assert doc["title"] == "24. Height-Slice Local Complexity"
    assert doc["url"] == "https://github.com/o/collatz-x/blob/HEAD/docs/24-slices.md"
    thm = recs["github:o/collatz-x/docs/24-slices.md#24.1"]
    assert (thm["kind"], thm["subkind"], thm["title"]) == (
        "statement",
        "theorem",
        "Theorem 24.1",
    )
    assert thm["local_only"] and unified._parent(thm) == doc["id"]
    assert "github:o/collatz-x/docs/24-slices.md#1" in recs


def test_index_finds_deep_text_and_export_drops_it(
    tmp_path: Path, monkeypatch: Any
) -> None:
    deep = "# Notes\n\ncollatz\n\n" + "filler words " * 900 + "zyzzyva rigidity\n"
    ghdocs.sync(
        call=call,
        get=lambda url: deep.encode(),
        base=tmp_path / "docs",
        seen={},
        seed_names=["o/collatz-x"],
    )
    monkeypatch.setattr(ghdocs, "root", lambda: tmp_path / "docs")
    db = tmp_path / "u.sqlite"
    unified.build(db, only=["github"], log=lambda m: None)
    hits = unified.Index(db).search("zyzzyva rigidity", 5)
    assert hits and hits[0]["id"].startswith("github:o/collatz-x/")
    out = tmp_path / unified_export.BLOB
    unified_export.export(out, db, log=lambda m: None)
    text = gzip.decompress(out.read_bytes()).decode()
    assert "github:o/collatz-x/README.md" in text
    assert "zyzzyva" not in text and "doc_path" not in text


def test_pdf_is_kept_as_extracted_text(tmp_path: Path, monkeypatch: Any) -> None:
    body = "A Collatz Preprint Title\n\nTheorem 1. " + "every cycle is long. " * 20
    monkeypatch.setattr(ghdocs, "pdf_text", lambda data: body)
    ghdocs.sync(call=call, get=get, base=tmp_path, seen={}, seed_names=["o/collatz-x"])
    recs = {r["id"]: r for r in ghdocs.records(tmp_path)}
    pdf = recs["github:o/collatz-x/paper/preprint.pdf"]
    assert pdf["title"] == "A Collatz Preprint Title" and pdf["text"] == body
    assert "github:o/collatz-x/paper/preprint.pdf#1" in recs


def test_email_like_file_name_does_not_stop_the_export() -> None:
    """Broke the backfill's export (23 Dec): a committed PDF named NAME@HOST20260908.pdf."""
    rid = "github:o/r/paper/ab@cd20260908.pdf"
    row = {"source": "github", "kind": "work", "id": rid, "local_only": 0}
    assert unified_export.public_record(row, []) is None


# a repo with a rule of its own: a small tree, listed one directory at a time
REPO = {
    "README.md": "# Readme\n\ncollatz",
    "src/code.py": "x = 1",
    "docs/a.md": "# A",
    "docs/deep/b.md": "# B",
    "paper/parts/one.tex": r"\section{One}",
    "paper/parts/contents.tex": r"\section{Contents}",
    "wiki/_index.md": "# wiki",
    "wiki/theory/_index.md": "# theory",
    "wiki/theory/area/L1_old/_index.md": "# L1",
    "wiki/theory/area/L2_open/_index.md": "# L2",
    "wiki/theory/area/L3_tier/_index.md": "# L3",
    "wiki/theory/area/L9_new/_index.md": "# L9",
    "wiki/standing.md": "# standing\n\n| id | claim | area | status | tier |\n| --- | --- | --- | --- | --- |\n"
    "| L1 | [old](theory/area/L1_old/_index.md) | a | proved | 0 |\n"
    "| L2 | [open](theory/area/L2_open/_index.md) | a | open | - |\n"
    "| L3 | [tier](theory/area/L3_tier/_index.md) | a | proved | 1 |\n"
    "| L9 | [new](theory/area/L9_new/_index.md) | a | proved | 0 |\n",
}
RULE: dict[str, Any] = {
    "include": [
        "README.md",
        "docs/**/*.md",
        "paper/parts/**/*.tex",
        "wiki/*/_index.md",
    ],
    "exclude": ["paper/parts/contents.tex"],
    "table": {
        "path": "wiki/standing.md",
        "status": ["open"],
        "min_tier": 1,
        "min_id": 9,
    },
}
PICKED = [
    "README.md",
    "docs/a.md",
    "docs/deep/b.md",
    "paper/parts/one.tex",
    "wiki/theory/_index.md",
    "wiki/theory/area/L9_new/_index.md",
    "wiki/theory/area/L3_tier/_index.md",
    "wiki/theory/area/L2_open/_index.md",
]


def repo_call(args: list[str]) -> str:
    url = args[1]
    assert "recursive" not in url  # truncated for a large repo
    if "/trees/" not in url:
        return json.dumps({"pushed_at": "p"})
    sha = url.rsplit("/", 1)[1]
    base = "" if sha == "HEAD" else bytes.fromhex(sha).decode()
    entries: dict[str, dict[str, Any]] = {}
    for path in REPO:
        if path.startswith(base):
            head, sep, _ = path[len(base) :].partition("/")
            entries[head] = (
                {"type": "tree", "path": head, "sha": f"{base}{head}/".encode().hex()}
                if sep
                else blob(head)
            )
    return json.dumps({"tree": list(entries.values())})


def repo_get(url: str) -> bytes:
    return REPO[url.split("/HEAD/")[1]].encode()


def test_override_selects_by_rule() -> None:
    got = ghdocs.select_override("o/r", RULE, repo_call, repo_get)
    assert got == PICKED


def test_sync_uses_the_rule_and_keeps_the_old_copy_on_failure(tmp_path: Path) -> None:
    def files() -> list[str]:
        man = ghdocs.manifest("o/r", tmp_path)
        assert man
        return [f["path"] for f in man["files"]]

    kw: dict[str, Any] = {"base": tmp_path, "seen": {}, "seed_names": ["o/r"]}
    res = ghdocs.sync(call=repo_call, get=repo_get, rules={"o/r": RULE}, **kw)
    assert res["docs"] == len(PICKED) and files() == PICKED

    def flaky(url: str) -> bytes:
        if url.endswith("b.md"):
            raise OSError("429")
        return repo_get(url)

    ghdocs.sync_repo("o/r", "p2", repo_call, repo_get, tmp_path, True, RULE)
    res = ghdocs.sync(
        call=repo_call,
        get=flaky,
        rules={"o/r": RULE},
        base=tmp_path,
        seen={"o/r": {"pushed_at": "p3"}},
        seed_names=["o/r"],
    )
    assert "kept as it was" in res["notes"][0] and files() == PICKED

    capped = RULE | {"max_docs": 2}
    ghdocs.sync_repo("o/r", "p4", repo_call, repo_get, tmp_path, True, capped)
    assert files() == PICKED[:2]


def test_tracked_overrides_load_and_a_broken_file_raises(tmp_path: Path) -> None:
    assert "plasma-ai/collatz" in ghdocs.overrides()
    assert ghdocs.overrides(tmp_path / "none.json") == {}
    (tmp_path / "bad.json").write_text('{"o/r": {}}')
    with pytest.raises(ValueError):
        ghdocs.overrides(tmp_path / "bad.json")
