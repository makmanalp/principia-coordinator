"""`principia notes top`: swarm cap, same-author discount, age adjustment, filters (synthetic graph, no network)."""
import json
import os  # noqa: F401
import sys  # noqa: F401

import pytest

from principia import notetop

DAY = 86400000
NOW = 100 * DAY


def note(i, author, cites=(), age=10, chan="findings", lean=False, part=""):
    return {"title": "note %s" % i, "author": author, "cites": list(cites), "t": NOW - age * DAY, "approx_t": False,
            "chan": chan, "lean": ["X"] if lean else [], "part": part, "parts_in_body": []}


def corpus(extra=()):
    info = {}
    for i in ("a", "b", "c", "t1", "t2", "t3"):
        info[i] = note(i, "u_" + i)
    info.update(extra)
    return info


def test_swarm_cap():
    # one author cites t1 from 30 notes; three other authors cite t2 once each
    info = corpus()
    for k in range(30):
        info["s%d" % k] = note("s%d" % k, "swarm", cites=["t1"])
    for a in ("a", "b", "c"):
        info[a]["cites"] = ["t2"]
    rows = notetop.rank(info)
    assert rows["t1"]["indeg"] == 30
    assert rows["t1"]["citers"] == 1 and rows["t2"]["citers"] == 3
    assert rows["t2"]["raw"] >= rows["t1"]["raw"] - 1e-9  # 3 independent citations are worth the whole 30-note swarm, no more
    # the capped weight is at most AUTHOR_CAP
    e = notetop.graph_edges(info)
    assert sum(w for (u, v), w in e.items() if v == "t1") == pytest.approx(notetop.AUTHOR_CAP)


def test_same_author_discount():
    info = corpus()
    info["t2"]["author"] = "u_a"
    info["a"]["cites"] = ["t1", "t2"]  # a cites t1 (other author) and its own t2
    e = notetop.graph_edges(info)
    assert e[("a", "t1")] == 1.0
    assert e[("a", "t2")] == pytest.approx(notetop.SAME_AUTHOR)
    assert notetop.rank(info)["t2"]["citers"] == 0  # self-author citers are not counted as unique citing authors


def test_book_notes_do_not_cite():
    info = corpus()
    info["a"]["cites"] = ["t1"]
    assert ("a", "t1") not in notetop.graph_edges(info, book={"a"})


def test_critique_audit_is_not_process_note():
    ng = notetop._kg()
    assert ng.is_book("Audit of the ledger", "findings")
    assert not ng.is_book("Audit of the 2-adic claim", "critique")  # a review, not bookkeeping
    assert ng.is_book("Ledger index audit", "critique")  # still BOOK without the word audit
    assert not ng.is_book("A plain finding", "findings")


def test_pagerank_sums_to_one_with_dangling():
    nodes = ["x", "y", "z"]
    pr = notetop.pagerank(nodes, {("x", "y"): 1.0})
    assert sum(pr.values()) == pytest.approx(1.0)
    assert pr["y"] > pr["x"] and pr["y"] > pr["z"]


def test_bonus_for_lean_and_part():
    info = corpus()
    info["t1"]["lean"] = ["Foo"]
    info["t2"]["part"] = "lean-0123456789ab"
    rows = notetop.rank(info)
    assert rows["t1"]["raw"] == pytest.approx(rows["t3"]["raw"] * notetop.LEAN_BONUS)
    assert rows["t2"]["raw"] == pytest.approx(rows["t3"]["raw"] * notetop.PART_BONUS)


def test_age_adjustment_lifts_new_notes():
    # old notes are cited a lot, new ones a little; a new note with the same citations as the old average ranks higher adjusted
    info = {}
    for k in range(40):
        info["old%d" % k] = note("old%d" % k, "o%d" % k, age=90 + (k * 7 % 40) * 0.01)
        info["new%d" % k] = note("new%d" % k, "n%d" % k, age=1 + (k * 7 % 40) * 0.01)
    for k in range(120):
        info["c%d" % k] = note("c%d" % k, "c%d" % k, age=30 + k * 0.01, cites=["old%d" % (k % 20)])
    info["newtop"] = note("newtop", "nt", age=1)
    for k in range(3):
        info["f%d" % k] = note("f%d" % k, "f%d" % k, age=0.5, cites=["newtop"])
    rows = notetop.rank(info)
    assert rows["newtop"]["raw"] < max(rows["old%d" % k]["raw"] for k in range(20))
    lst_adj = notetop.listing(info, rows, n=0)
    lst_raw = notetop.listing(info, rows, n=0, raw=True)
    pos = lambda lst: [r["id"] for r in lst].index("newtop")
    assert pos(lst_adj) < pos(lst_raw)
    assert rows["newtop"]["adj"] > rows["newtop"]["raw"]  # young bin expects less than 1


def test_age_curve_floor_and_interpolation():
    f = notetop.age_curve([0, 10, 20, 30, 40] * 4, [1, 2, 3, 4, 5] * 4)
    assert f(0) == pytest.approx(1) and f(40) == pytest.approx(5) and f(25) == pytest.approx(3.5)
    assert notetop.age_curve([], [])(5) == 1.0


def test_listing_filters_only_the_listing():
    info = corpus()
    info["a"]["cites"] = ["t1"]
    info["b"]["cites"] = ["t1"]
    info["b"]["chan"] = "critique"
    info["t3"]["t"] = NOW - 80 * DAY
    rows = notetop.rank(info)
    allr = notetop.listing(info, rows, n=0)
    assert allr[0]["id"] == "t1"
    # author filter: ranks are within the filtered list, scores unchanged
    mine = notetop.listing(info, rows, n=0, author="@u_t1")
    assert [r["id"] for r in mine] == ["t1"] and mine[0]["adj"] == next(r["adj"] for r in allr if r["id"] == "t1")
    assert [r["id"] for r in notetop.listing(info, rows, n=0, channel="critique")] == ["b"]
    recent = [r["id"] for r in notetop.listing(info, rows, n=0, since=30)]
    assert "t3" not in recent and "t1" in recent
    assert len(notetop.listing(info, rows, n=2)) == 2


def test_cli_on_tiny_cache(tmp_path, capsys):
    cache = tmp_path / "cache"
    cache.mkdir()
    (cache / "channels.json").write_text(json.dumps([{"slug": "findings", "updated_at": 1}]))
    ids = ["n-%010x" % i for i in range(1, 4)]
    page = ""
    for i, (nid, au) in enumerate(zip(ids, ("ann", "bob", "cyd"))):
        cite = " see %s" % ids[0] if i else ""
        page += '## Title %d\n\n<a id="%s"></a>*2026-12-1%d 10:00 UTC · @%s via x · M*\nbody%s\n\n' % (i, nid, i + 1, au, cite)
    (cache / "findings.md").write_text(page)
    out = tmp_path / "top.json"
    notetop.main(["--cache", str(cache), "--meta", str(tmp_path / "none.json"), "--lean-index", str(tmp_path / "none"), "--json", "--write", "--out", str(out)])
    got = json.loads(capsys.readouterr().out)
    assert got[0]["id"] == ids[0] and got[0]["citers"] == 2
    doc = json.loads(out.read_text())
    assert doc["notes"][0]["id"] == ids[0] and "body" not in doc["notes"][0]
    notetop.main(["--cache", str(cache), "--meta", str(tmp_path / "none.json"), "--lean-index", str(tmp_path / "none"), "--author", "bob"])
    assert ids[1] in capsys.readouterr().out
