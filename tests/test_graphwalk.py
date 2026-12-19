"""principia/graphwalk.py: PPR on a small fixture graph, graph loading from a tiny unified index, --expand, leans-on."""

from __future__ import annotations

import json
import sqlite3
from pathlib import Path

import pytest

from principia import graphwalk as gw
from principia import unified


def chain(n: int) -> gw.Graph:
    g = gw.Graph()
    for i in range(n):
        g.add_node(f"c{i}", f"corpus:{i}", "corpus")
    for i in range(n - 1):
        g.add_edge(i, i + 1, "cites")
    return g


def test_ppr_sums_to_one_and_decays() -> None:
    g = chain(5)
    p = g.ppr([0])
    assert sum(p.values()) == pytest.approx(1.0, abs=1e-4)
    assert (
        p[1] > p[2] > p[3] > p[4] and p[0] > p[2]
    )  # degree lifts node 1 over the seed


def test_ppr_known_value_two_nodes() -> None:
    g = chain(2)  # 0 - 1 undirected: p0 = a + (1-a) p1, p1 = (1-a) p0
    a = 0.2
    p = g.ppr([0], alpha=a, iters=200, tol=1e-12)
    p0 = a / (1 - (1 - a) ** 2)
    assert p[0] == pytest.approx(p0, abs=1e-6)
    assert p[1] == pytest.approx((1 - a) * p0, abs=1e-6)


def test_restart_raises_seed_mass() -> None:
    g = chain(4)
    assert g.ppr([0], alpha=0.5)[0] > g.ppr([0], alpha=0.1)[0]


def test_dangling_node_returns_mass_to_seed() -> None:
    g = gw.Graph()
    for i in range(2):
        g.add_node(f"c{i}", f"corpus:{i}", "corpus")
    g.add_edge(0, 1, "cites")
    p = g.ppr([0], directed=True)  # 1 has no out-edge
    assert sum(p.values()) == pytest.approx(1.0, abs=1e-4)
    assert p[0] > p[1] > 0


def test_directed_does_not_walk_backwards() -> None:
    g = chain(3)
    assert g.ppr([2], directed=True).get(0, 0.0) == 0.0
    assert 2 in g.ppr([0], directed=True)


def test_seed_weights_and_empty() -> None:
    g = chain(3)
    assert g.ppr([]) == {}
    p = g.ppr({0: 3.0, 2: 1.0})
    assert p[0] > p[2]


@pytest.fixture()
def tiny_db(tmp_path: Path) -> str:
    path = tmp_path / "u.sqlite"
    db = sqlite3.connect(path)
    db.executescript(unified.SCHEMA)
    recs = [
        (
            "corpus:P1",
            "corpus",
            "work",
            "Alpha (2000) Stopping times",
            "Terras density of stopping times",
            "openalex:P1",
            "[]",
        ),
        (
            "corpus:P2",
            "corpus",
            "work",
            "Beta (2010) Cycles",
            "A survey. It cites Alpha (2000) Stopping times for density.",
            "openalex:P2",
            "[]",
        ),
        (
            "corpus:P3",
            "corpus",
            "work",
            "Gamma (2020) Unrelated",
            "Nothing here",
            "openalex:P3",
            "[]",
        ),
        (
            "notes:n-1",
            "notes",
            "internal",
            "note one",
            "We use Beta for cycles",
            "principia:note:n-1",
            '["mali"]',
        ),
        (
            "notes:n-2",
            "notes",
            "internal",
            "note two",
            "We use Beta for cycles",
            "principia:note:n-2",
            '["mali"]',
        ),
        (
            "notes:n-3",
            "notes",
            "internal",
            "note three",
            "Alpha",
            "principia:note:n-3",
            '["other"]',
        ),
    ]
    for i, (rid, src, kind, title, text, cid, authors) in enumerate(recs, 1):
        db.execute(
            "INSERT INTO records(rowid,id,source,kind,subkind,title,text,cid,authors,ids,signals,tags) VALUES (?,?,?,?,?,?,?,?,?,?,?,?)",
            (
                i,
                rid,
                src,
                kind,
                "paper" if src == "corpus" else "note",
                title,
                text,
                cid,
                authors,
                "{}",
                "{}",
                "",
            ),
        )
    db.executemany(
        "INSERT INTO links VALUES (?,?,?)",
        [
            ("corpus:P2", "refs", "corpus:P1"),
            ("notes:n-1", "mentions", "corpus:P2"),
            ("notes:n-2", "mentions", "arxiv:2001.0001"),
            ("notes:n-3", "mentions", "corpus:P1"),
            ("notes:n-1", "mentions", "principia:lean-abc"),
            ("notes:n-1", "mentions", "notes:n-2"),
        ],
    )
    db.execute("INSERT INTO xref VALUES ('openalex:P2','arxiv:2001.0001','ext')")
    db.commit()
    db.close()
    return str(path)


def test_load_resolves_ids_and_makes_bare_nodes(tiny_db: str) -> None:
    g = gw.load(tiny_db)
    assert (
        g.node("corpus:P2") == g.node("openalex:P2") == g.node("arxiv:2001.0001")
    )  # xref twin
    c = g.counts()
    assert (
        c["edges"]["cites"] == 1
        and c["edges"]["note->paper"] == 3
        and c["edges"]["note->note"] == 1
    )
    assert c["nodes"]["bare"] == 1  # the Lean/part target
    assert gw.load(tiny_db) is g  # cached per process


def test_expand_lists_neighbours_not_in_main(tiny_db: str) -> None:
    g = gw.load(tiny_db)
    hits = [{"id": "corpus:P2", "id_curie": "openalex:P2", "title": "Beta"}]
    res = gw.expand(hits, "cycles", g=g, db_path=tiny_db)
    ids = [r["id"] for r in res["related"]]
    assert "corpus:P2" not in ids and "corpus:P1" in ids and "notes:n-1" in ids
    p1 = next(r for r in res["related"] if r["id"] == "corpus:P1")
    assert p1["via"][0] == {"rank": 1, "edge": "cited by the hit"}
    assert p1["snippet"]
    assert "corpus:P3" not in ids  # unconnected: not a neighbour


def test_expand_main_hit_becomes_linked_note(tiny_db: str) -> None:
    g = gw.load(tiny_db)
    hits = [
        {"id": "corpus:P2", "id_curie": "openalex:P2", "title": "Beta"},
        {"id": "corpus:P1", "id_curie": "openalex:P1", "title": "Alpha"},
    ]
    res = gw.expand(hits, "", g=g, db_path=tiny_db)
    assert "corpus:P1" not in [r["id"] for r in res["related"]]
    assert res["linked"]["corpus:P2"] == [2]
    gw.attach_json(hits, res)
    assert hits[0]["linked_to"] == [2] and "related" in hits[0]


def test_expand_caps_per_seed(tiny_db: str) -> None:
    g = gw.load(tiny_db)
    res = gw.expand(
        [{"id": "corpus:P2", "id_curie": "openalex:P2", "title": "B"}],
        "",
        cap=1,
        g=g,
        db_path=tiny_db,
    )
    assert len(res["related"]) == 1


def test_leans_on_ranks_papers_by_project_notes(tiny_db: str) -> None:
    out = gw.leans_on(10, "mali", g=gw.load(tiny_db), db_path=tiny_db)
    ids = [p["id"] for p in out["papers"]]
    assert out["seeds"] == 2 and ids[0] == "corpus:P2" and "corpus:P1" in ids
    assert out["papers"][0]["notes"] == 2  # n-1 and n-2 (via the xref twin)
    allp = gw.leans_on(10, None, g=gw.load(tiny_db), db_path=tiny_db)
    assert allp["seeds"] == 3


def test_leans_main_json(
    tiny_db: str, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(unified, "db_path", lambda: tiny_db)
    assert gw.leans_main(["--json", "--n", "5"]) == 0
    assert json.loads(capsys.readouterr().out)["papers"][0]["id"] == "corpus:P2"


def test_expand_drops_neighbour_that_copies_a_main_hit(tiny_db: str) -> None:
    """A neighbour with the same title as a listed hit (another source's copy of the work) is not a neighbour (#352)."""
    g = gw.load(tiny_db)
    db = sqlite3.connect(tiny_db)
    title = "Alpha (2000) Stopping times"
    row = db.execute("SELECT title FROM records WHERE id='corpus:P1'").fetchone()
    assert row[0] == title
    db.close()
    hits = [
        {"id": "corpus:P2", "id_curie": "openalex:P2", "title": "Beta (2010) Cycles"},
        {
            "id": "x:copy",
            "id_curie": "",
            "title": title,
        },  # main list holds a copy of P1 under another id
    ]
    res = gw.expand(hits, "", g=g, db_path=tiny_db)
    assert "corpus:P1" not in [r["id"] for r in res["related"]]
