"""principia/zenodo_lean.py: .lean files of Zenodo deposits, read as data (fake fetchers, no network)."""

import json

from principia import paths, unified, zenodo_lean as zl

SRC = """import Mathlib
@[simp] theorem lte_all_levels (p : Nat) : True := trivial
private def geomSum_helper : Nat := 0
-- theorem commented_out : False
noncomputable def CollatzNS.bandDegree : Nat := 0
"""


def record(names=("A.lean", "paper.pdf", "../evil.lean"), size=None):
    return {
        "conceptrecid": 100000,
        "files": [
            {
                "key": n,
                "size": len(SRC) if size is None else size,
                "links": {"self": f"https://zenodo.org/f/{n}"},
            }
            for n in names
        ],
    }


def scan(tmp_path, ids, get_json=lambda u: record(), got=None):
    def get_bytes(url):
        if got is not None:
            got.append(url)
        return SRC.encode()

    return zl.scan(
        ids,
        tmp_path / "z.json",
        get_json,
        get_bytes,
        cache=tmp_path / "cache",
        today="2026-12-24",
        sleep=lambda s: None,
    )


def test_scan_stores_file_and_declaration_names(tmp_path):
    got: list[str] = []
    assert scan(tmp_path, ["10.5281/zenodo.100001"], got=got) == (1, 1, 0)
    e = zl.load(tmp_path / "z.json")["100001"]
    # basename only, so a path in a file name cannot leave the cache
    assert e["files"] == ["A.lean", "evil.lean"] and e["concept"] == "100000"
    assert e["decls"] == {
        "lte_all_levels": "A.lean",
        "geomSum_helper": "A.lean",
        "CollatzNS.bandDegree": "A.lean",
    }
    assert sorted(p.name for p in (tmp_path / "cache" / "100001").iterdir()) == [
        "A.lean",
        "evil.lean",
    ]
    assert len(got) == 2  # never the PDF
    assert scan(tmp_path, ["100001"], got=got) == (0, 0, 0) and len(got) == 2


def test_failed_lookup_is_retried_and_big_or_foreign_files_are_not_read(tmp_path):
    def boom(u):
        raise OSError("down")

    assert scan(tmp_path, ["100001"], boom) == (0, 0, 1)
    got: list[str] = []
    big = lambda u: record(names=("A.lean",), size=zl.MAX_BYTES + 1)  # noqa: E731
    assert scan(tmp_path, [], big, got=got) == (1, 1, 0)  # the earlier failure
    assert not got and zl.load(tmp_path / "z.json")["100001"]["decls"] == {}


def test_find_and_card_line(tmp_path, monkeypatch):
    scan(tmp_path, ["100001"])
    store = zl.load(tmp_path / "z.json")
    assert zl.find("lte_all_levels", store) == [("100001", "lte_all_levels")]
    assert zl.find("the lte of all levels", store) == []
    assert zl.find("bandDegree", store) == []  # the name as written is qualified
    monkeypatch.setattr(paths, "data_path", lambda n, quiet=False: tmp_path / "z.json")
    for h in (
        {"doi": "10.5281/zenodo.100001"},
        {"ids": {"doi": ["10.5281/zenodo.100000"]}},  # concept DOI
        {"url": "https://zenodo.org/records/100001"},
    ):
        assert zl.card_line(h).startswith("comes with Lean: A.lean, evil.lean")
    assert zl.card_line({"doi": "10.5281/zenodo.999999"}) == ""


def test_lit_local_finds_a_paper_by_its_deposit_lemma(tmp_path, monkeypatch):
    from principia.litsrc.base import record as rec

    db = tmp_path / "u.sqlite"
    paper = rec(
        "corpus",
        "W1",
        "work",
        "preprint",
        title="Modular graphs",
        text="An abstract.",
        extra={"doi": "10.5281/zenodo.100001"},
    )
    monkeypatch.setattr(unified.Builder, "records_of", lambda self, name: [dict(paper)])
    unified.build(db, ["corpus"], log=lambda m: None)
    scan(tmp_path, ["100001"])
    monkeypatch.setattr(zl, "store_path", lambda: tmp_path / "z.json")
    hits = unified.local_search("lte_all_levels", path=db)[0]
    assert [h["id"] for h in hits] == ["corpus:W1"]
    assert hits[0]["lean_match"] == "lte_all_levels"
    assert "comes with Lean" in unified.fmt_hit(hits[0])
    assert json.dumps(hits)  # --json carries it
    assert (
        unified.local_search("lte_all_levels", filters={"kind": "formal"}, path=db)[0]
        == []
    )


def test_a_deleted_deposit_is_not_a_failure_and_not_retried(tmp_path) -> None:
    """#618: a 410 record was stored as an error and asked for again every run."""
    import urllib.error

    def gone(url: str):
        raise urllib.error.HTTPError(url, 410, "GONE", None, None)

    path = tmp_path / "z.json"
    assert zl.scan(["10.5281/zenodo.25330078"], path, get_json=gone, sleep=lambda s: None) == (1, 0, 0)
    assert zl.scan(["10.5281/zenodo.25330078"], path, get_json=gone, sleep=lambda s: None) == (0, 0, 0)
