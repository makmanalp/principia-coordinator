"""principia/concepts.py: the concepts table, its ROSETTA links, the lint, and the works/concepts tables of the public export."""

import gzip
import json
import sqlite3
from pathlib import Path

import pytest

from principia import concepts, rosetta, unified_export as X, unified_tables as T, works
from principia.litkit.jsonschema_lite import validate

ROSETTA_FIXTURE = """| Project term / result | External equivalent | Status | Source (ours) | Source (external) |
|---|---|---|---|---|
| contact T^i x = T^j y<br>Concept: coalescence | coalescence of trajectories | Same | n-aaaaaaaaaa | LaDue (UNREF) |
| gate<br>Concept: concept:no-such-thing | one link | Internal | n-bbbbbbbbbb | |
| Merge (equal clocks) | LaDue coalescence | Same | n-cccccccccc | LaDue (UNREF) |
"""
CS = [
    {
        "id": "concept:coalescence",
        "label": "coalescence",
        "kind": "notion",
        "aliases": ["merging of orbits"],
        "sources": ["arxiv:1709.02979"],
    },
    {
        "id": "concept:collatz-conjecture",
        "label": "Collatz conjecture",
        "kind": "problem",
        "aliases": ["Syracuse problem"],
        "status": "open",
        "asof": "2026-12-17",
        "status_src": ["doi:10.1017/fmp.2022.8"],
        "sources": ["doi:10.1017/fmp.2022.8"],
        "not": ["concept:coalescence"],
    },
]


def rows():
    return rosetta.parse_text(ROSETTA_FIXTURE)[0]


def test_rosetta_concept_line_is_a_link_not_part_of_the_term():
    r = rows()
    assert r[0]["term"] == "contact T^i x = T^j y" and r[0]["concepts"] == [
        "coalescence"
    ]
    assert r[2]["concepts"] == []


def test_project_terms_come_from_rosetta_only():
    t = concepts.rosetta_terms(rows())
    assert [x["term"] for x in t["concept:coalescence"]] == ["contact T^i x = T^j y"]


def test_lint_clean_and_each_failure():
    assert concepts.lint([dict(c) for c in CS], rows()[:1]) == []
    bad = concepts.lint(
        [
            {**CS[0], "sources": []},
            {**CS[1], "status_src": []},
            {**CS[1], "id": "Concept:Bad"},
        ],
        [],
    )
    text = "\n".join(bad)
    assert (
        "no sources" in text
        and "status without status_src" in text
        and "not concept:<kebab-slug>" in text
    )
    assert any(
        "not a CURIE" in p
        for p in concepts.lint([{**CS[0], "canonical": ["junk"]}], [])
    )
    assert any(
        "not a concept in the file" in p
        for p in concepts.lint([{**CS[0], "broader": ["concept:ghost"]}], [])
    )
    assert any("no-such-thing" in p for p in concepts.lint(CS, rows()))
    assert any("duplicate" in p for p in concepts.lint(CS + CS[:1], []))


def test_warnings_list_same_rows_without_concept():
    w = concepts.warnings(rows())
    assert len(w) == 1 and "Merge" in w[0]


def test_match_phrases_and_no_plain_words():
    cs = [dict(c) for c in CS] + [
        {
            "id": "concept:x",
            "label": "leaf",
            "kind": "notion",
            "sources": ["arxiv:1709.02979"],
        }
    ]
    got = concepts.match("what is the Syracuse problem status", cs)
    assert [c["id"] for c, _, _ in got] == ["concept:collatz-conjecture"]
    assert (
        concepts.match("coalescence of orbits", cs)[0][0]["id"] == "concept:coalescence"
    )
    assert concepts.match("an a b", cs) == []


def test_tables_roundtrip_in_sqlite():
    db = sqlite3.connect(":memory:")
    assert concepts.tables(db, [dict(c) for c in CS]) == 2
    assert (
        db.execute(
            "select count(*) from concept_labels where concept='concept:coalescence'"
        ).fetchone()[0]
        == 2
    )
    assert (
        db.execute("select target from concept_links where rel='not'").fetchone()[0]
        == "concept:coalescence"
    )


def test_shipped_table_is_sound():
    """work/lit/concepts.jsonl lints clean against the real ROSETTA, and the seed's ROSETTA links are derived."""
    cs = concepts.load()
    assert len(cs) >= 30
    assert concepts.lint(cs) == []
    terms = {c["id"]: c.get("project_terms") for c in cs}
    assert terms["concept:coalescence"] and terms["concept:price-rank"]


def test_public_rows_have_only_public_keys_and_validate():
    for r in concepts.public_rows():
        assert set(r) <= set(concepts.PUBLIC_KEYS)
        assert validate(r, T.schema("concepts")) == [], r["id"]


MEM = works.Membership(
    [
        works.Row("work:aaa", "corpus:W1", "preprint", "founder", "auto", "2026-12-19"),
        works.Row(
            "work:aaa", "ccc:Lagarias1985", "card", "strong:doi", "auto", "2026-12-19"
        ),
        works.Row("work:aaa", "corpus:W2", "vor", "strong:doi", "auto", "2026-12-19"),
        works.Row("work:bbb", "corpus:W9", "vor", "founder", "auto", "2026-12-19"),
    ]
)
RECS = {
    "corpus:W1": {
        "id": "corpus:W1",
        "cid": "openalex:W1",
        "title": "preprint title",
        "ids": {"arxiv": ["1"]},
    },
    "corpus:W2": {
        "id": "corpus:W2",
        "cid": "openalex:W2",
        "title": "VOR title",
        "authors": ["Lagarias"],
        "date": "1985",
        "ids": {"doi": ["10.1/x"]},
    },
    "ccc:Lagarias1985": {"id": "ccc:Lagarias1985", "title": "card"},
}


def test_works_rows_head_by_role_and_only_public_members():
    ws = T.works_rows(RECS, MEM)
    assert [w["id"] for w in ws] == ["work:aaa"]  # work:bbb has no exported member
    w = ws[0]
    assert w["title"] == "VOR title" and w["date"] == "1985" and w["n_members"] == 3
    assert [m["id"] for m in w["members"]] == [
        "corpus:W2",
        "corpus:W1",
        "ccc:Lagarias1985",
    ]
    assert w["ids"] == {"arxiv": ["1"], "doi": ["10.1/x"]}
    assert validate(w, T.schema("works")) == []


def test_write_table_is_deterministic_and_refuses_bad_rows(tmp_path: Path):
    a = T.write_table(tmp_path / "a.jsonl.gz", T.works_rows(RECS, MEM), "works")
    b = T.write_table(tmp_path / "b.jsonl.gz", T.works_rows(RECS, MEM), "works")
    assert a["sha256"] == b["sha256"] and a["records"] == 1
    with pytest.raises(ValueError):
        T.write_table(
            tmp_path / "c.jsonl.gz",
            [{"id": "nope", "title": "t", "members": [], "n_members": 0}],
            "works",
        )


def test_scan_table_flags_text_and_emails(tmp_path: Path):
    p = tmp_path / "t.jsonl.gz"
    with gzip.open(p, "wt") as f:
        f.write(
            json.dumps(
                {"id": "work:a", "title": "mail me a@b.org", "members": [], "text": "x"}
            )
            + "\n"
        )
    bad = X.scan_table(p)
    assert any("email" in b for b in bad) and any("body/text" in b for b in bad)
