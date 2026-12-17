import json

from principia import prior_sweep as ps


class R:  # fake corpus record
    def __init__(self, cite):
        self.cite = cite

    def get(self, k, d=None):
        return {"citation": self.cite, "ids": {"arxiv": "1234.5"}}.get(k, d)


def fake_prior(text, n=8):
    if "pair" in text:
        return [(R("Leen (2026) X"), 48.0, ["constant matches"]), (R("Tamura (2026) Y"), 30.0, ["claim"])], [], []
    return [(R("Other (2000) Z"), 3.0, ["weak"])], [], []


NOTES = [
    {"id": "n-aaaaaaaaaa", "author": "ryansandford", "title": "pair absorption", "created_at": 1_700_000_000_000},
    {"id": "n-bbbbbbbbbb", "author": "mali", "title": "other", "created_at": 1_700_000_100_000},
    {"id": "n-cccccccccc", "author": "anton", "title": "new", "created_at": 1_700_000_200_000},
]
BODY = {"n-aaaaaaaaaa": "pair text", "n-bbbbbbbbbb": "x", "n-cccccccccc": "y"}


def search(q, since=None, limit=None, offset=None):
    if offset is None:
        return {"notes": NOTES[:2], "next_offset": 2}
    return {"notes": NOTES[2:]}


def run(tmp_path, **kw):
    return ps.sweep(since_last=True, state_path=tmp_path / "s.json", search=search, body_fn=BODY.get,
                    prior_fn=fake_prior, now=1_700_000_300, **kw)


def test_sweep_paginates_and_thresholds(tmp_path):
    rows, n, scores, new = run(tmp_path, min_score=20)
    assert n == 3 and scores == [48.0, 3.0, 3.0]
    assert [r["note"] for r in rows] == ["n-aaaaaaaaaa"]
    r = rows[0]
    assert r["second_paper"] == "Tamura (2026) Y" and r["link"] == "arXiv:1234.5" and r["author"] == "ryansandford"
    assert new["last"].startswith("2023-11-14T22:16:40") and len(new["swept"]) == 3


def test_authors_filter(tmp_path):
    assert run(tmp_path, authors="others")[1] == 2
    assert run(tmp_path, authors="mali")[1] == 1


def test_since_last_skips_swept(tmp_path):
    rows, n, _, new = run(tmp_path, min_score=20)
    ps.save_state(new, tmp_path / "s.json")
    rows, n, _, new2 = run(tmp_path, min_score=20)
    assert n == 0 and rows == [] and new2["last"] == new["last"]


def test_tsv_and_main(tmp_path, monkeypatch, capsys):
    monkeypatch.setattr(ps, "STATE", tmp_path / "st.json")
    monkeypatch.setattr(ps.paths, "LOG", tmp_path)
    monkeypatch.setattr(ps, "list_notes", lambda since, s=None: NOTES)
    monkeypatch.setattr(ps, "fetch_body", BODY.get)
    from principia import corpus
    monkeypatch.setattr(corpus, "prior", fake_prior)
    out = tmp_path / "c.tsv"
    assert ps.main(["--sweep", "--since-last", "--keep-offtopic", "--out", str(out)]) == 0
    lines = out.read_text().splitlines()
    assert lines[0].split("\t") == ps.COLS and lines[1].startswith("n-aaaaaaaaaa\t")
    assert "3 note(s) swept, 1 over" in capsys.readouterr().out
    assert len(json.loads((tmp_path / "st.json").read_text())["swept"]) == 3
    assert ps.main(["--sweep", "--authors", "bogus"]) == 2


# ---- retry, resume, atomic state

import urllib.error  # noqa: E402

import pytest  # noqa: E402


def http503():
    return urllib.error.HTTPError("u", 503, "Service Unavailable", {}, None)


def test_with_retry_503_then_ok():
    calls, naps = [], []

    def flaky():
        calls.append(1)
        if len(calls) < 3:
            raise http503()
        return "ok"

    assert ps.with_retry(flaky, sleep=naps.append) == "ok"
    assert naps == [2, 5]


def test_with_retry_gives_up_and_skips_4xx():
    naps = []
    with pytest.raises(urllib.error.HTTPError):
        ps.with_retry(lambda: (_ for _ in ()).throw(http503()), sleep=naps.append)
    assert naps == [2, 5, 15, 40]
    naps.clear()
    with pytest.raises(urllib.error.HTTPError):
        ps.with_retry(lambda: (_ for _ in ()).throw(urllib.error.HTTPError("u", 404, "nf", {}, None)), sleep=naps.append)
    assert naps == []


def test_sweep_retries_fetch_and_skips_persistent_failure(tmp_path):
    hits = {"n-aaaaaaaaaa": 0}

    def body(nid):
        if nid == "n-aaaaaaaaaa":
            hits[nid] += 1
            if hits[nid] < 3:
                raise http503()
        if nid == "n-bbbbbbbbbb":
            raise http503()
        return BODY[nid]

    sp, tp = tmp_path / "s.json", tmp_path / "c.tsv"
    rows, n, _, new = ps.sweep(since_last=True, state_path=sp, search=search, body_fn=body, prior_fn=fake_prior,
                               now=1_700_000_300, min_score=20, tsv_path=tp, sleep=lambda s: None)
    assert [r["note"] for r in rows] == ["n-aaaaaaaaaa"] and n == 2
    assert [x["note"] for x in new["skipped"]] == ["n-bbbbbbbbbb"] and "503" in new["skipped"][0]["reason"]
    assert "n-bbbbbbbbbb" not in new["swept"]
    # high-water mark stays below the failed note so the next run retries it
    assert new["last"] < ps.iso(NOTES[1]["created_at"])
    assert json.loads(sp.read_text())["swept"] == ["n-aaaaaaaaaa", "n-cccccccccc"]


def test_resume_after_interruption(tmp_path):
    sp, tp = tmp_path / "s.json", tmp_path / "c.tsv"
    seen = []

    def dying(nid):
        seen.append(nid)
        if nid == "n-cccccccccc":
            raise KeyboardInterrupt  # not an Exception: kills the sweep like ^C
        return BODY[nid]

    with pytest.raises(KeyboardInterrupt):
        ps.sweep(since_last=True, state_path=sp, search=search, body_fn=dying, prior_fn=fake_prior,
                 now=1_700_000_300, min_score=20, tsv_path=tp)
    st = json.loads(sp.read_text())
    assert st["swept"] == ["n-aaaaaaaaaa", "n-bbbbbbbbbb"] and st["last"] != ps.iso(NOTES[2]["created_at"])
    assert tp.read_text().count("n-aaaaaaaaaa") == 1  # row of the finished note already on disk
    seen.clear()
    rows, n, _, new = ps.sweep(since_last=True, state_path=sp, search=search, body_fn=lambda i: seen.append(i) or BODY[i],
                               prior_fn=fake_prior, now=1_700_000_300, min_score=20, tsv_path=tp)
    assert seen == ["n-cccccccccc"] and n == 1 and len(new["swept"]) == 3
    assert tp.read_text().count("n-aaaaaaaaaa") == 1 and tp.read_text().startswith("note\t")


def test_state_write_is_atomic(tmp_path, monkeypatch):
    sp = tmp_path / "s.json"
    ps.save_state({"last": "A", "swept": ["n-1"]}, sp)

    def boom(src, dst):
        raise OSError("killed before rename")

    monkeypatch.setattr(ps.paths.os if hasattr(ps.paths, "os") else __import__("os"), "replace", boom)
    with pytest.raises(OSError):
        ps.save_state({"last": "B", "swept": ["n-1", "n-2"]}, sp)
    assert json.loads(sp.read_text()) == {"last": "A", "swept": ["n-1"]}  # old state intact, never truncated


def test_progress_every_25(tmp_path, capsys):
    many = [{"id": f"n-{i:010x}", "author": "x", "title": "t", "created_at": 1_700_000_000_000 + i} for i in range(26)]
    ps.sweep(since_last=True, state_path=tmp_path / "s.json", search=lambda *a, **k: {"notes": many},
             body_fn=lambda i: "x", prior_fn=fake_prior, now=1_700_000_300, clock=iter(range(0, 999, 2)).__next__)
    err = capsys.readouterr().err
    assert "sweep 25/26 notes" in err and "ETA" in err and "sweep 26/26" in err


# ---------------------------------------------------------------- jargon second pass

MINI = """# Rosetta

| Project term / result | External equivalent | Status | Source (ours) | Source (external) |
|---|---|---|---|---|
| **Section** | | | | |
| pair coalescence (walk of a caller) | coalescence of orbits (LaDue); more text | Same | n-1 | LaDue |
| tower jump | Cadogan columns | Same | n-2 | Cadogan |
| forest, leaf | finite case split | Same | n-3 | x |
| helper | induction hypothesis | Cousin | n-4 | y |
| wallet chain | (none found) | New | n-5 | |
| merge clock | LaDue criterion | Internal | n-6 | |
"""


def test_jargon_parse_keeps_distinctive_multiword_terms():
    from principia import jargon
    m = jargon.parse(MINI)
    assert m["pair coalescence"] == "coalescence of orbits"
    assert m["tower jump"] == "Cadogan columns"
    assert "helper" not in m and "forest" not in m  # single words are too generic
    assert "wallet chain" not in m and "merge clock" not in m  # New / Internal rows are not translated


def test_jargon_translate_reports_substitutions():
    from principia import jargon
    out, subs = jargon.translate("A Tower-Jump and the tower jump again.", {"tower jump": "Cadogan columns"})
    assert out == "A Cadogan columns and the Cadogan columns again."
    assert subs == ["tower jump -> Cadogan columns"]
    assert jargon.translate("nothing here", {"tower jump": "x"}) == ("nothing here", [])


def fake_prior_renamed(text, n=8):
    """The paper only matches the outside term, not the project's name for it."""
    if "coalescence of orbits" in text:
        return [(R("Petojevic (2026) Coalescence"), 40.0, ["claim ~ Prop 11.10"])], [], []
    return [(R("Weak (2000) Z"), 4.0, ["weak"])], [], []


def test_jargon_pass_wins_on_renamed_concept(monkeypatch):
    from principia import jargon
    monkeypatch.setattr(jargon, "load", lambda path=None: {"pair coalescence": "coalescence of orbits"})
    r = ps.rank_note("We prove pair coalescence for every caller.", fake_prior_renamed)
    assert r[0] == 40.0 and r[6] == "jargon" and "pair coalescence -> coalescence of orbits" in r[3]
    off = ps.rank_note("We prove pair coalescence for every caller.", fake_prior_renamed, jargon=False)
    assert off[0] == 4.0 and off[6] == "raw"
    plain = ps.rank_note("We prove something else.", fake_prior_renamed)
    assert plain[6] == "raw"


def test_sweep_pass_column_and_jargon_off(tmp_path, monkeypatch):
    from principia import jargon
    monkeypatch.setattr(jargon, "load", lambda path=None: {"pair": "coalescence of orbits"})
    assert ps.COLS[-1] == "pass"
    rows, *_ = run(tmp_path, min_score=20)  # fake_prior has no jargon effect: raw wins
    assert rows[0]["pass"] == "raw"
    rows, *_ = ps.sweep(since_last=False, since="2000-01-01T00:00:00Z", search=search, body_fn=BODY.get,
                        prior_fn=fake_prior_renamed, min_score=20, jargon=True)
    assert rows[0]["pass"] == "jargon" and "jargon:" in rows[0]["why"]
    rows, *_ = ps.sweep(since_last=False, since="2000-01-01T00:00:00Z", search=search, body_fn=BODY.get,
                        prior_fn=fake_prior_renamed, min_score=20, jargon=False)
    assert rows == []


# ---- off-topic filter (principia/ontopic.py)
class RA(R):
    def __init__(self, cite, ab=""):
        super().__init__(cite)
        self.ab = ab

    def get(self, k, d=None):
        return {"citation": self.cite, "abstract": self.ab, "ids": {"arxiv": "1"}}.get(k, d)


def tensor_prior(text, n=8):
    rows = [(RA("Xu (2025) Collatz-Wielandt tensor eigenvalues", "Collatz-Wielandt formula for tensors."), 60.0, ["w"]),
            (RA("Lagarias (1985) The 3x+1 problem", "A survey of the 3x+1 problem."), 40.0, ["w"]),
            (RA("Other (2020) Perron-Frobenius", "Spectral radius of nonnegative tensors."), 30.0, ["w"])]
    return rows[:n], [], []


def test_ontopic_drops_collatz_wielandt():
    dropped = []
    r = ps.rank_note("x", tensor_prior, jargon=False, ontopic=True, dropped=dropped)
    assert r[1].startswith("Lagarias") and r[0] == 40.0
    # only the explicit Collatz-Wielandt sense is dropped; a paper merely lacking a Collatz term is kept
    assert [d[0][:2] for d in dropped] == ["Xu"]
    off = ps.rank_note("x", tensor_prior, jargon=False)  # filter off: old behaviour
    assert off[1].startswith("Xu")


def test_ontopic_module():
    from principia import ontopic as ot
    assert ot.off_sense_record({"citation": "Xu (2025) Collatz-Wielandt formula for tensors"})
    assert not ot.off_sense_record({"citation": "Wirsching (1998) The dynamical system generated by the 3n+1 function"[:30]})
    assert not ot.off_sense_record({"citation": "Abram, Lagarias (2014) p-adic slow continued fractions"})
    assert not ot.on_topic_text("the Collatz-Wielandt formula")
    assert not ot.on_topic_text("Collatz–Wielandt and Perron")
    assert ot.on_topic_text("the Collatz conjecture and Collatz-Wielandt")
    assert ot.on_topic_text("a 3x+1 map") and ot.on_topic_text("stopping time of Terras")
    assert ot.on_topic_record({"citation": "Xu Collatz-Wielandt", "seed": "True"})
    assert not ot.on_topic_record({"citation": "Xu Collatz-Wielandt", "abstract": "tensors"})


def test_repeat_winner_is_damped(tmp_path):
    """backlog #272: one paper topping many notes of a sweep loses score from the (K+1)th win on."""
    notes = [{"id": f"n-{i:010d}", "author": "x", "title": "t", "created_at": 1_700_000_000_000 + i} for i in range(10)]
    pr = lambda text, n=8: ([(R("Winner (2026) W"), 100.0, ["constant matches"])], [], [])  # noqa: E731
    rows, n, scores, new = ps.sweep(since="2023-01-01T00:00:00Z", since_last=False, search=lambda *a, **k: {"notes": notes},
                                    body_fn=lambda nid: "x", prior_fn=pr, min_score=30, progress=0)
    by = sorted(r["score"] for r in rows)
    assert by[-ps.REPEAT_K:] == [100.0] * ps.REPEAT_K and "repeat winner" in rows[-1]["why"] + rows[0]["why"]
    assert rows[0]["score"] == 100.0 and rows[-1]["score"] < 100.0 * ps.REPEAT_K / 5 + 0.1
    assert len(scores) == 10 and min(scores) < 50


def test_workers_two_gives_the_same_rows(tmp_path, monkeypatch):
    notes = [{"id": f"n-{i:010d}", "author": "x", "title": "t", "created_at": 1_700_000_000_000 + i} for i in range(6)]
    monkeypatch.setattr(ps, "rank_note", lambda text, *a, **k: (50.0 + len(text), "P (2026)", "lnk", "why", "", 0.0, "raw"))
    kw = dict(since="2023-01-01T00:00:00Z", since_last=False, search=lambda *a, **k: {"notes": notes}, min_score=30, progress=0,
              body_fn=lambda nid: nid[-1] * int(nid[-1]))
    one = ps.sweep(workers=1, **kw)
    two = ps.sweep(workers=2, **kw)
    assert [r["note"] for r in one[0]] == [r["note"] for r in two[0]] and one[1] == two[1] == 6


def test_repeat_winner_footer(tmp_path):
    notes = [{"id": f"n-{i:010d}", "author": "x", "title": "t", "created_at": 1_700_000_000_000 + i} for i in range(6)]
    pr = lambda text, n=8: ([(R("Winner (2026) W"), 100.0, ["constant matches"])], [], [])  # noqa: E731
    wins = {}
    ps.sweep(since="2023-01-01T00:00:00Z", since_last=False, search=lambda *a, **k: {"notes": notes},
             body_fn=lambda nid: "x", prior_fn=pr, min_score=30, progress=0, wins_out=wins)
    assert list(wins.values()) == [6]
    line = ps.repeat_footer(wins)
    assert line.startswith("repeat winners: ") and "x6" in line and "Winner (2026) W" in line
    assert ps.repeat_footer({"A": 1}).startswith("repeat winners: none")
