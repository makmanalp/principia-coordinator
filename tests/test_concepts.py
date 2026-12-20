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


def test_tables_roundtrip_in_sqlite(request):
    db = sqlite3.connect(":memory:")
    request.addfinalizer(db.close)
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
    assert concepts.lint() == []  # with the real tombstones and id ledger
    terms = {c["id"]: c.get("project_terms") for c in cs}
    assert terms["concept:coalescence"] and terms["concept:price-rank"]


def test_public_rows_have_only_public_keys_and_validate():
    tomb_keys = {"id", "retired", "merged_into", "replaced_by", "reason", "asof"}
    for r in concepts.public_rows():
        assert set(r) <= set(concepts.PUBLIC_KEYS) | (
            tomb_keys if r.get("retired") else set()
        )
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
        "cid": "openalex:W1000001",
        "title": "preprint title",
        "ids": {"arxiv": ["1"]},
    },
    "corpus:W2": {
        "id": "corpus:W2",
        "cid": "openalex:W1000002",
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


# ---- id stability: tombstones, the id ledger, redirects (#291)
T0 = {
    "id": "concept:old-name",
    "relation": "merged_into",
    "target": "concept:collatz-conjecture",
    "reason": "same problem under its old name",
    "asof": "2026-12-19",
}


def test_resolve_follows_chains_and_stops_on_loops():
    t = [
        T0,
        {
            **T0,
            "id": "concept:older",
            "relation": "replaced_by",
            "target": "concept:old-name",
        },
        {**T0, "id": "concept:gone", "relation": "retired", "target": ""},
        {**T0, "id": "concept:a", "target": "concept:b"},
        {**T0, "id": "concept:b", "target": "concept:a"},
    ]
    assert concepts.resolve("concept:older", t) == "concept:collatz-conjecture"
    assert (
        concepts.resolve("concept:collatz-conjecture", t)
        == "concept:collatz-conjecture"
    )
    assert concepts.resolve("concept:gone", t) == ""
    assert concepts.resolve("concept:a", t) in ("concept:a", "concept:b")  # loop ends


def test_lint_refuses_a_removed_id_without_tombstone():
    ledger = ["concept:coalescence", "concept:collatz-conjecture", "concept:vanished"]
    bad = concepts.lint([dict(c) for c in CS], [], [], ledger)
    assert any("concept:vanished" in p and "no tombstone" in p for p in bad)
    ok = concepts.lint(
        [dict(c) for c in CS], [], [{**T0, "id": "concept:vanished"}], ledger
    )
    assert ok == []


def test_lint_checks_tombstone_rows():
    cs = [dict(c) for c in CS]
    for t, needle in (
        ({**T0, "id": "concept:coalescence"}, "live again"),
        ({**T0, "target": "concept:nowhere"}, "does not resolve"),
        ({**T0, "relation": "renamed"}, "relation"),
        ({**T0, "reason": ""}, "no reason"),
        ({**T0, "asof": "yesterday"}, "date"),
        ({**T0, "id": "old-name"}, "kebab"),
    ):
        assert any(needle in p for p in concepts.lint(cs, [], [t], [])), needle
    assert any("duplicate" in p for p in concepts.lint(cs, [], [T0, T0], []))


def test_links_to_a_retired_id_are_stale_not_unknown():
    cs = [{**CS[0], "related": ["concept:old-name"]}, dict(CS[1])]
    bad = concepts.lint(cs, [], [T0], [])
    assert any("retired" in p and "concept:collatz-conjecture" in p for p in bad)
    rr = rosetta.parse_text(
        ROSETTA_FIXTURE.replace("concept:no-such-thing", "old-name")
    )[0]
    assert any("retired" in p for p in concepts.lint(cs[1:], rr, [T0], []))


def test_tombstones_roundtrip_in_tsv_sqlite_and_export(tmp_path: Path, request):
    f = tmp_path / "r.tsv"
    f.write_text(
        "# head\nconcept:old-name\tmerged_into\tconcept:collatz-conjecture\tsame\t2026-12-19\n"
        "concept:dead\tretired\t\tnot a thing\t2026-12-19\n"
    )
    ts = concepts.read_tombstones(f)
    assert [t["id"] for t in ts] == ["concept:old-name", "concept:dead"]
    db = sqlite3.connect(":memory:")
    request.addfinalizer(db.close)
    concepts.tables(db, [dict(c) for c in CS], ts)
    assert db.execute(
        "select target from concept_redirects where concept='concept:old-name'"
    ).fetchone() == ("concept:collatz-conjecture",)
    rows_ = concepts.public_rows([dict(c) for c in CS], ts)
    by = {r["id"]: r for r in rows_}
    assert by["concept:old-name"] == {
        "id": "concept:old-name",
        "retired": True,
        "reason": "same",
        "merged_into": "concept:collatz-conjecture",
        "asof": "2026-12-19",
    }
    assert "merged_into" not in by["concept:dead"] and by["concept:dead"]["retired"]
    assert [r["id"] for r in rows_] == sorted(by)
    for r in rows_:
        assert validate(r, T.schema("concepts")) == [], r["id"]


def test_retire_moves_the_row_to_a_tombstone(tmp_path: Path):
    cf, rf, lf = tmp_path / "c.jsonl", tmp_path / "r.tsv", tmp_path / "ids.txt"
    cf.write_text("\n".join(json.dumps(c) for c in CS) + "\n")
    lf.write_text("concept:coalescence\nconcept:collatz-conjecture\n")
    msg = concepts.retire(
        "concept:coalescence",
        "merged_into",
        "concept:collatz-conjecture",
        "test",
        "2026-12-19",
        concepts_file=cf,
        redirects_file=rf,
        ledger_file=lf,
    )
    assert "retired concept:coalescence" in msg
    live = [json.loads(x)["id"] for x in cf.read_text().splitlines()]
    assert live == ["concept:collatz-conjecture"]
    ts = concepts.read_tombstones(rf)
    assert ts[0]["target"] == "concept:collatz-conjecture"
    assert concepts.lint([{**c} for c in CS[1:]], [], ts, concepts.read_ledger(lf)) == [
        p for p in concepts.lint(CS[1:], [], ts, concepts.read_ledger(lf))
    ]  # deterministic
    assert not any(
        "tombstone" in p
        for p in concepts.lint(CS[1:], [], ts, concepts.read_ledger(lf))
    )
    for bad in (
        ("concept:nope", "retired", ""),
        ("concept:collatz-conjecture", "merged_into", "concept:ghost"),
    ):
        with pytest.raises(ValueError):
            concepts.retire(
                *bad,
                "r",
                "2026-12-19",
                concepts_file=cf,
                redirects_file=rf,
                ledger_file=lf,
            )


# ---- the concept card above search results (#291 step 9)
CARD_CS = [
    {
        **CS[1],
        "aliases": ["Syracuse problem", "Kakutani's problem", "Kakutani problem"],
        "status_note": "no accepted proof",
        "canonical": ["doi:10.1/a", "doi:10.1/b"],
        "lean": ["lean:fc:collatz_conjecture"],
        "project_terms": ["Sparse", "merge clock (two-parameter)"],
        "rosetta": ["12:Same", "13:Same"],
    },
    {
        "id": "concept:collatz-wielandt",
        "label": "Collatz-Wielandt formula (other sense)",
        "kind": "disambiguation",
        "aliases": ["Collatz-Wielandt"],
        "note": "a different Collatz",
        "sources": ["url:https://en.wikipedia.org/wiki/Perron-Frobenius_theorem"],
    },
]
CARD_CS[0]["not"] = ["concept:collatz-wielandt"]


def test_card_for_an_old_name_has_status_papers_and_the_other_sense():
    titles = {"doi:10.1/a": "Paper A"}
    [c] = concepts.card("Syracuse problem status", CARD_CS, lambda x: titles.get(x, ""))
    assert (
        c["id"] == "concept:collatz-conjecture" and c["matched"] == "Syracuse problem"
    )
    assert c["status"] == "open" and c["asof"] == "2026-12-17"
    assert c["canonical"] == [
        {"id": "doi:10.1/a", "title": "Paper A"},
        {"id": "doi:10.1/b"},
    ]
    assert c["not"] == [
        {
            "id": "concept:collatz-wielandt",
            "label": "Collatz-Wielandt formula (other sense)",
        }
    ]
    text = "\n".join(concepts.card_lines([c]))
    assert (
        "status: open (asof 2026-12-17): no accepted proof" in text
        and "Paper A" in text
    )
    assert "not: Collatz-Wielandt formula" in text


def test_card_folds_apostrophes_and_variants():
    for q in ("Kakutani's problem", "kakutani problem solved", "SYRACUSE PROBLEM"):
        assert concepts.card(q, CARD_CS)[0]["id"] == "concept:collatz-conjecture", q


def test_disambiguation_card_and_no_card_for_plain_words():
    [d] = concepts.card("Collatz-Wielandt formula for tensors", CARD_CS)
    assert d["kind"] == "disambiguation" and d["note"] == "a different Collatz"
    assert (
        concepts.card("sparse matrix solver library", CARD_CS) == []
    )  # 'Sparse' alone is a plain word
    assert concepts.card(
        "merge clock of two orbits", CARD_CS
    )  # a several-word project term still earns one


def test_card_is_at_most_two_and_status_line_is_the_one_liner():
    assert len(concepts.card("Syracuse problem and Collatz-Wielandt", CARD_CS)) == 2
    assert (
        concepts.status_line("concept:collatz-conjecture", CARD_CS)
        == "open (no accepted proof; asof 2026-12-17)"
    )
    assert concepts.status_line("concept:collatz-wielandt", CARD_CS) == ""


def test_pinned_status_hit_quotes_the_concept_status():
    from principia import unified

    assert "open (" in unified.status_note() and "asof" in unified.status_note()


def test_offsense_regex_is_documented_by_the_disambiguation_concept():
    """ontopic.OFFSENSE stays code; the concept names the same phrase, so the card and the filter cannot drift apart."""
    from principia import ontopic

    cs = concepts.read()
    [d] = [c for c in cs if c["id"] == "concept:collatz-wielandt"]
    assert d["kind"] == "disambiguation"
    assert any(ontopic.OFFSENSE.search(a) for a in [d["label"], *d["aliases"]])
    assert concepts.card("Collatz–Wielandt formula", cs)[0]["id"] == d["id"]
