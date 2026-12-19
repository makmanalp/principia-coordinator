"""principia/erdosai.py: erdosproblems.ai pages (front matter, sync walk, records, export by licence). Fixtures are shortened copies
of real pages of github.com/plasma-ai/erdos (19 Dec 2026); no network."""

from pathlib import Path

import pytest

from principia import erdosai as E
from principia import unified_export as X

PROBLEM = """---
name: problems/number_theory/E1135
title: Problem 1135
desc: |
  Asks whether every orbit of the shortcut Collatz map reaches $1$; open.
tags:
- Number theory
- Iterated functions
status: open
claim: none
updated: 2026-11-26T23:47:12Z
---

# Problem 1135

***

**Statement.** Define f(n)=n/2 or (3n+1)/2.

## Linked library material

- [[../library/number_theory/terras_1976_stopping_time_problem/_index|terras_1976_stopping_time_problem]]
- [[../library/number_theory/terras_1976_stopping_time_problem/theorem_1_1|terras / theorem_1_1]]
- [[../library/number_theory/knight_2026_high_cycles/_index|knight_2026_high_cycles]]
"""
TERRAS = """---
name: number_theory/terras_1976_stopping_time_problem
desc: |
  The founding density result on problem 1135.
license: LicenseRef-CC-BY
updated: 2026-10-07T20:33:23Z
---

# number_theory/terras_1976_stopping_time_problem

***

Riho Terras, *A stopping time problem on the positive
integers*, Acta Arith. 30 (1976) 241-252.

Source: PDF; journal record (https://www.impan.pl/get/doi/10.4064/aa-30-3-241-252, read 2026-10-02).

**Bears on.** [[../wiki/problems/number_theory/E1135/_index|#1135]]
"""
KNIGHT = """---
name: number_theory/knight_2026_high_cycles
license: CC-BY-4.0
updated: 2026-10-08T01:29:58Z
---

***

Kevin Knight, *Collatz High Cycles Do Not Exist*, Discrete Math. **349** (2026), DOI 10.1016/j.disc.2025.114812.
"""
CLAIMS_IDX = """---
name: problems/number_theory/E1135/claims
---

[[problems/number_theory/E1135/claims/2026_06_19_axiommath|2026_06_19_axiommath]]: a Lean file.
"""
CLAIM = """---
name: problems/number_theory/E1135/claims/2026_06_19_axiommath
title: AxiomProver's Lean proof that the set has lower density zero
desc: |
  AxiomProver's Lean 4 file proves a density statement. Not audited here.
authors:
- AxiomProver
status: claimed
claim: disproved
scope: full
evidence:
- reviewed
- refereed
published: 2026-06-19
links:
- url: https://github.com/AxiomMath/erdos-public/blob/abc/solution.lean
  kind: formalization
  date: 2026-06-19
- url: https://www.erdosproblems.com/forum/thread/1134#post-7068
  kind: discussion
updated: 2026-10-07T22:51:53Z
---

**Claim.** The file proves a lower density zero statement.
"""
FILES = {
    "wiki/problems/number_theory/E1135/_index.md": PROBLEM,
    "wiki/problems/number_theory/E1135/claims/_index.md": CLAIMS_IDX,
    "wiki/problems/number_theory/E1135/claims/2026_06_19_axiommath.md": CLAIM,
    "library/number_theory/terras_1976_stopping_time_problem/_index.md": TERRAS,
    "library/number_theory/knight_2026_high_cycles/_index.md": KNIGHT,
}


@pytest.fixture
def store(tmp_path, monkeypatch):
    monkeypatch.setattr(E, "store_path", lambda: tmp_path / "erd" / "collatz.json")
    monkeypatch.setattr(E, "SEED_PROBLEMS", ("wiki/problems/number_theory/E1135",))
    monkeypatch.setattr(E, "EXTRA_LIBRARY", ())
    return tmp_path


class Gh:
    def __init__(self, files: dict[str, str] | None = None):
        self.files = dict(FILES if files is None else files)
        self.paths: list[str] = []

    def __call__(self, path: str) -> str | None:
        self.paths.append(path)
        return self.files.get(path)


def test_front_matter_scalars_blocks_lists_and_dict_lists():
    fm, body = E.parse_page(CLAIM)
    assert fm["status"] == "claimed" and fm["claim"] == "disproved"
    assert fm["desc"].startswith("AxiomProver's Lean 4 file")
    assert fm["authors"] == ["AxiomProver"] and fm["evidence"] == [
        "reviewed",
        "refereed",
    ]
    assert fm["links"][0] == {
        "url": "https://github.com/AxiomMath/erdos-public/blob/abc/solution.lean",
        "kind": "formalization",
        "date": "2026-06-19",
    }
    assert body.lstrip().startswith("**Claim.**")


def test_card_links_keep_cards_only_once():
    fm, body = E.parse_page(PROBLEM)
    assert E.card_links(body) == [
        "library/number_theory/terras_1976_stopping_time_problem",
        "library/number_theory/knight_2026_high_cycles",
    ]


def test_own_ids_from_citation_or_doi_url():
    _, terras = E.parse_page(TERRAS)
    _, knight = E.parse_page(KNIGHT)
    assert E.own_ids(terras) == {"doi": "10.4064/aa-30-3-241-252"}  # only inside a URL
    assert E.own_ids(knight) == {"doi": "10.1016/j.disc.2025.114812"}


def test_sync_walks_problem_claims_and_cards(store):
    gh = Gh()
    res = E.sync(gh, now=5.0)
    assert res["total"] == 5 and len(res["new"]) == 5 and not res["changed"]
    assert all(p in FILES for p in gh.paths)  # nothing outside the walk
    assert (
        "library/number_theory/terras_1976_stopping_time_problem/theorem_1_1.md"
        not in gh.paths
    )  # cards only
    res2 = E.sync(Gh(), now=6.0)
    assert not res2["new"] and not res2["changed"]
    files = dict(FILES)
    files["library/number_theory/knight_2026_high_cycles/_index.md"] = (
        KNIGHT + "\nMore.\n"
    )
    assert E.sync(Gh(files), now=7.0)["changed"] == [
        "library/number_theory/knight_2026_high_cycles/_index.md"
    ]


def test_sync_with_nothing_found_raises(store):
    with pytest.raises(ValueError):
        E.sync(Gh({}), now=1.0)


def test_records_schema_ids_links_and_licence_flag(store):
    E.sync(Gh(), now=5.0)
    recs = {r["id"]: r for r in E.records()}
    assert set(recs) == {
        "erd:number_theory/E1135",
        "erd:number_theory/E1135/claims/2026_06_19_axiommath",
        "erd:library/number_theory/terras_1976_stopping_time_problem",
        "erd:library/number_theory/knight_2026_high_cycles",
    }  # the claims index page is navigation, not a record
    t = recs["erd:library/number_theory/terras_1976_stopping_time_problem"]
    assert (t["kind"], t["subkind"], t["source"], t["local_only"]) == (
        "work",
        "paper",
        "erd",
        False,
    )
    assert t["title"] == "A stopping time problem on the positive integers"
    assert {"rel": "same_as", "target": "doi:10.4064/aa-30-3-241-252"} in t["links"]
    assert {"rel": "bears_on", "target": "erd:number_theory/E1135"} in t["links"]
    assert t["date"] == "1976" and t["url"].startswith(
        "https://erdosproblems.ai/wiki/library/"
    )
    p = recs["erd:number_theory/E1135"]
    assert (p["kind"], p["subkind"], p["status"]) == ("statement", "problem", "open")
    c = recs["erd:number_theory/E1135/claims/2026_06_19_axiommath"]
    assert (c["subkind"], c["status"], c["trust"], c["date"]) == (
        "remark",
        "claimed",
        "refereed",
        "2026-06-19",
    )
    assert (
        c["authors"] == ["AxiomProver"]
        and c["extra"]["claim"] == "disproved"
        and c["extra"]["problem"] == "number_theory/E1135"
    )
    assert {"rel": "part_of", "target": "erd:number_theory/E1135"} in c["links"]
    assert [x["target"] for x in c["links"] if x["rel"] == "formalized_by"] == [
        "https://github.com/AxiomMath/erdos-public/blob/abc/solution.lean"
    ]
    assert set(t) >= set(
        "id cid source kind subkind trust status title text url alt_urls date updated authors tags links local_only provenance extra".split()
    )


def test_cc_by_records_export_with_text_and_attribution():
    row = {
        "source": "erd",
        "kind": "work",
        "id": "erd:library/x",
        "local_only": 0,
        "text": "page text",
        "title": "t",
        "subkind": "paper",
        "trust": "unreviewed",
        "status": "n/a",
        "url": None,
        "date": None,
        "authors": "[]",
        "tags": "[]",
        "ids": "{}",
        "signals": "{}",
        "quality": 0.1,
        "extra": "{}",
        "parent": None,
        "cid": None,
    }
    out = X.public_record(row, [])
    assert out is not None and out["text"] == "page text"
    assert (
        "erd" in X.TEXT_OK
        and "CC-BY" in X.LICENCES["erd"]["licence"]
        and "attribution" in X.LICENCES["erd"]
    )
    assert "erd" in X.record_schema()["properties"]["source"]["enum"]


def test_unified_index_finds_a_claim(store, tmp_path, monkeypatch):
    from principia import unified as U

    E.sync(Gh(), now=5.0)
    db = tmp_path / "u.sqlite"
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(db))
    U.build(db, only=["erd"], log=lambda m: None)
    ix = U.Index(db)
    try:
        hits = ix.search("AxiomProver Lean lower density zero", 5, {"source": "erd"})
        assert (
            hits
            and hits[0]["id"] == "erd:number_theory/E1135/claims/2026_06_19_axiommath"
        )
    finally:
        ix.close()


def test_store_path_is_in_the_lit_cache():
    assert Path(E.store_path()).parts[-2:] == ("erd", "collatz.json")
