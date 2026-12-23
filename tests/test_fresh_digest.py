"""work/corpus/fresh.py (filters, dedupe, since-state, retries) and new_digest.py, offline fixtures only."""
import datetime
import importlib.util
import json
from pathlib import Path

import pytest  # noqa: F401

D = Path(__file__).resolve().parent.parent / "work" / "corpus"


def _load(name):
    import sys
    sys.path.insert(0, str(D))
    spec = importlib.util.spec_from_file_location(name, D / f"{name}.py")
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


fresh = _load("fresh")
nd = _load("new_digest")


def cand(title, abstract="", authors=(), **kw):
    return {**dict(title=title, abstract=abstract, authors=list(authors), year=2026, arxiv="", doi="", hal=""), **kw}


def test_filter_accepts_real_and_rejects_noise():
    assert fresh.relevant(cand("A proof sketch for the 3x+1 problem"))
    assert fresh.relevant(cand("Dynamics of a map", "The Collatz map ... the Collatz conjecture ..."))
    assert not fresh.relevant(cand("Dynamics of a map", "Mentions Collatz once only."))
    assert not fresh.relevant(cand("Layered oxides", "Ruddlesden-Popper phases A_{n+1}B_nO_{3n+1} 3n+1 3n+1"))
    assert not fresh.relevant(cand("Collatz-Wielandt formula for nonnegative matrices"))
    assert not fresh.relevant(cand("3n+1 and Collatz in ecology", authors=["Jana Collatz"]))


def test_dedupe_by_doi_arxiv_title():
    k = fresh.Known()
    k.add(doi="10.5281/ZENODO.1", arxiv="2601.00001v2", title="Some Great Collatz Paper!")
    assert k.has(cand("x", doi="https://doi.org/10.5281/zenodo.1"))
    assert k.has(cand("x", arxiv="2601.00001"))
    assert k.has(cand("some great collatz paper"))
    assert k.has(cand("x", doi="10.48550/arXiv.2601.00001"))
    assert not k.has(cand("A different paper", doi="10.5281/zenodo.2"))


def test_collector_skips_old_known_and_irrelevant():
    k = fresh.Known(); k.add(title="Known Collatz Thing")
    col = fresh.Collector(k, 2025, "2026-12-01"); s = fresh.Src("t")
    col.add(cand("Known Collatz Thing"), s)
    col.add(cand("New 3x+1 result", arxiv="2612.1v1"), s)
    col.add(cand("New 3x+1 result", arxiv="2612.1"), s)       # same paper again
    col.add(dict(cand("Old 3x+1"), year=2020), s)
    assert list(col.C) == ["ax:2612.1"] and s.hits == 1


def test_since_state(tmp_path):
    assert fresh.default_since({"last_ok": "2026-12-10"}) == "2026-12-07"
    assert fresh.default_since({}, today=datetime.date(2026, 12, 16)) == "2026-12-02"
    assert fresh.default_since({"last_ok": "junk"}, today=datetime.date(2026, 12, 16)) == "2026-12-02"
    p = tmp_path / "added.tsv"
    assert fresh.record_added(str(p), ["a", "b"], "2026-12-16") == 2
    assert fresh.record_added(str(p), ["b", "c"], "2026-12-17") == 1
    assert p.read_text() == "a\t2026-12-16\nb\t2026-12-16\nc\t2026-12-17\n"


def test_get_retries_then_reports():
    calls = []

    def bad(req, timeout):
        calls.append(1)
        raise TimeoutError("timed out")
    fresh.BUD.left = 100
    x, err = fresh.get("http://x/y?q=1", tries=3, sleep=lambda s: None, opener=bad)
    assert x == b"" and err == "timeout" and len(calls) == 3

    class R:
        def read(self): return b"ok"
    n = []

    def flaky(req, timeout):
        n.append(1)
        if len(n) < 2: raise OSError("boom")
        return R()
    assert fresh.get("http://x", tries=3, sleep=lambda s: None, opener=flaky) == (b"ok", "")


def test_src_status_line():
    s = fresh.Src("zenodo"); s.calls = 3; s.hits = 0
    assert "ok" in s.line()
    s.fail("timeout")
    assert s.status == "timeout" and "timeout" in s.line()


def test_digest(tmp_path):
    (tmp_path / "papers.tsv").write_text(
        "rank\tkey\tcitation\tyear\ttier\tseed\tdoi\tarxiv\turl\tpagerank\n"
        "1\tW1\tCore Author (1985) Core paper. Journal\t1985\tA\tTrue\t\t\t\t0.1\n"
        "2\tW2\tAnn Lee, Bo Chan, Cy D, Di E (2026) New 3x+1 result. Zenodo\t2026\tC\tFalse\t10.5281/zenodo.9\t\thttps://doi.org/10.5281/zenodo.9\t0.01\n"
        "3\tW3\tZed (2026) Old thing. arXiv\t2026\tD\tFalse\t\t2601.1\t\t0.0\n"
        "4\tW4\tQ (2026) Unlinked. X\t2026\tB\tFalse\t\t\t\t0.0\n")
    (tmp_path / "graph.tsv").write_text("from\tto\trelation\nW2\tW1\tcites\n")
    (tmp_path / "index_public.jsonl").write_text(json.dumps({"key": "W2", "abstract": "We show a thing about orbits. And more text follows here."}) + "\n")
    (tmp_path / "added.tsv").write_text("10.5281/zenodo.9\t2026-12-16\nW4\t2026-12-09\n")  # W3 undated: not listed
    out = tmp_path / "NEW.md"
    nd.main(["--corpus", str(tmp_path), "--out", str(out), "--today", "2026-12-17"])
    t = out.read_text()
    assert t.index("Week of 2026-12-14") < t.index("Week of 2026-12-07")
    assert "**New 3x+1 result** — Ann Lee, Bo Chan, Cy D et al. (2026)" in t
    assert "https://doi.org/10.5281/zenodo.9" in t and "*preprint*" in t and "**core**" in t
    assert "We show a thing about orbits." in t and "And more text" not in t
    assert "Old thing" not in t and "[]()" not in t


def test_gist_trims():
    assert nd.gist("Abstract: " + "word " * 100).endswith("…")
    assert nd.gist("") == ""


def test_snow_new_candidates(tmp_path):
    sn = _load("snow_new")
    p = tmp_path / "added.tsv"
    p.write_text("2512.20031\t2026-12-10\n10.1/abc\t2026-11-01\nW3\t2026-12-12\nW5\t2026-12-12\n")
    A = sn.load_added(str(p))
    nodes = {"W1": {"arxiv": "2512.20031"}, "W2": {"doi": "https://doi.org/10.1/ABC"}, "W3": {}, "W4": {}, "W5": {}, "X9": {}}
    done = {"h1:W5"}
    assert sn.new_candidates(nodes, done, A, "2026-12-01") == ["W1", "W3"]
    assert sn.new_candidates(nodes, done, A, "2026-10-01") == ["W1", "W2", "W3"]
    assert sn.new_candidates(nodes, {"h3:W1", "h1:W5"}, A, "2026-12-01") == ["W3"]


ICE = "Ice-nucleating particles in hailstones"


def test_hailstone_meteorology_is_not_collatz():
    """Regression (19 Dec): 'ice-nucleating particles in hailstones' headed NEW.md because 'hailstone' counted alone."""
    from principia import ontopic

    assert not ontopic.on_topic_text(ICE)
    assert not ontopic.on_topic_text("Hailstone growth in a thunderstorm. We study hailstone size and hailstone fall speed in hail storms.")
    assert not fresh.relevant(cand(ICE, "Hailstones carry ice-nucleating particles; hailstones form in clouds."))
    assert not fresh.relevant(cand("Hailstones in the atmosphere", "hailstone hailstone hailstone"))
    assert not nd.on_topic({"key": "x", "citation": f"A Smith (2026) {ICE}. Journal of Atmospheric Science"}, {}, set())


def test_hailstone_sequence_still_counts():
    from principia import ontopic

    assert ontopic.on_topic_text("The hailstone sequence of integers")
    assert ontopic.on_topic_text("Hailstone numbers and the Collatz conjecture")
    assert ontopic.on_topic_text("Hailstones, the Syracuse problem")  # another Collatz-type term decides
    assert fresh.relevant(cand("Hailstone sequences revisited"))


def test_collector_refuses_an_empty_id(capsys):
    """#524: a HAL hit with an empty halId and a non-Latin title would be keyed 'title:'."""
    col = fresh.Collector(fresh.Known(), 2025, "2026-12-01")
    col.add(cand("コラッツ予想", hal=""), fresh.Src("hal"))
    assert not col.C and "コラッツ予想" in capsys.readouterr().err
