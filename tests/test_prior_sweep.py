import json
import subprocess
import sys
import threading
import warnings
from pathlib import Path

from principia import paths, prior_sweep as ps


class R:  # fake corpus record
    def __init__(self, cite):
        self.cite = cite

    def get(self, k, d=None):
        return {"citation": self.cite, "ids": {"arxiv": "1234.5"}}.get(k, d)


def fake_prior(text, n=8, min_sig=0):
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
    assert ps.COLS[9] == "pass"  # the text columns follow it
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
    assert len(scores) == 10 and min(scores) < 60


def _pool_body(nid):  # module level: worker processes import these by name
    return nid[-1] * int(nid[-1])


def _pool_prior(text, n=8):
    return [(R("P (2026) P"), 50.0 + len(text), ["why"])], [], []


def _pool_sweep(workers):
    notes = [{"id": f"n-{i:010d}", "author": "x", "title": "t", "created_at": 1_700_000_000_000 + i} for i in range(6)]
    return ps.sweep(since="2023-01-01T00:00:00Z", since_last=False, search=lambda *a, **k: {"notes": notes}, min_score=30,
                    progress=0, body_fn=_pool_body, prior_fn=_pool_prior, workers=workers)


def test_workers_two_gives_the_same_rows():
    one, two = _pool_sweep(1), _pool_sweep(2)
    assert one[0] == two[0] and one[1] == two[1] == 6 and len(one[0]) == 6


def test_workers_four_gives_the_same_rows():
    """#593: the cap went from 2 to 4 (shared CPU); four processes still give the one-process rows."""
    one, four = _pool_sweep(1), _pool_sweep(4)
    assert one[0] == four[0] and four[1] == 6


def test_workers_flag_is_capped_at_four(monkeypatch, tmp_path):
    seen = []

    def fake_sweep(*a, **k):
        seen.append(k["workers"])
        raise RuntimeError("stop")  # main reports it and returns 1; no state is written

    monkeypatch.setattr(ps, "sweep", fake_sweep)
    for asked in ("3", "9"):
        assert ps.main(["--since", "2026-01-01", "--out", str(tmp_path / "c.tsv"), "--workers", asked]) == 1
    assert seen == [3, 4]


def test_workers_do_not_fork_a_threaded_parent():
    """23 Dec (#396): Python 3.12+ warned "multi-threaded, use of fork() may lead to deadlocks" for the worker pool."""
    stop = threading.Event()
    thread = threading.Thread(target=stop.wait)
    thread.start()
    try:
        with warnings.catch_warnings(record=True) as seen:  # "error" would not fail: CPython swallows this one
            warnings.simplefilter("always")
            assert _pool_sweep(2)[1] == 6
    finally:
        stop.set()
        thread.join()
    assert not [str(w.message) for w in seen if "fork()" in str(w.message)]


def test_launcher_reimport_does_not_run_the_cli():
    """spawn and forkserver workers re-import principia.py as __mp_main__; unguarded, each would run the command again."""
    code = f"import runpy; runpy.run_path({str(paths.ROOT / 'principia.py')!r}, run_name='__mp_main__'); print('ok')"
    out = subprocess.run([sys.executable, "-I", "-c", code], capture_output=True, text=True, timeout=60)
    assert (out.returncode, out.stdout) == (0, "ok\n"), out.stderr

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


# ---- 18 Dec noise (Sorbet168 judged 33 of the top 40 false): resumed runs, Stacks, audit notes, repeated constants

def test_repeat_damping_survives_an_interrupted_run(tmp_path):
    """The sweep was split by a reboot: the second run started its win counts at 0 and McKoy won 23 of the top 40 undamped."""
    notes = [{"id": f"n-{i:010d}", "author": "x", "title": "t", "created_at": 1_700_000_000_000 + i} for i in range(10)]
    sp, tp = tmp_path / "s.json", tmp_path / "c.tsv"
    pr = lambda text, n=8: ([(R("Winner (2026) W"), 100.0, ["constant matches"])], [], [])  # noqa: E731

    def dying(nid):
        if nid == "n-0000000006":
            raise KeyboardInterrupt
        return "x"

    kw = dict(since_last=True, state_path=sp, search=lambda *a, **k: {"notes": notes}, prior_fn=pr, now=1_700_000_300,
              min_score=30, progress=0, tsv_path=tp)
    with pytest.raises(KeyboardInterrupt):
        ps.sweep(body_fn=dying, **kw)
    assert json.loads(sp.read_text())["wins"] == {"Winner (2026) W": 6}
    rows, n, _, new = ps.sweep(body_fn=lambda nid: "x", **kw)
    assert n == 4 and all(r["score"] < 100.0 * ps.REPEAT_K / 7 + 0.1 for r in rows)  # wins 7..10, not 1..4
    assert new["wins"] == {}  # a finished sweep starts the next one from zero


def test_stacks_lemma_is_not_prior_art():
    """n-63f36ad082 (a decimal-heavy compute note) topped at 80 on a Stacks Project lemma."""
    stacks = {"citation": "[stacks statement/lemma] examples-defos-lemma-continuity", "key": "stacks:x"}
    paper = {"citation": "Kari (2012) Cellular Automata, the Collatz Conjecture and Powers of 3/2", "key": "k"}
    pr = lambda t, n=8: ([(stacks, 80.0, ["claim"]), (paper, 12.0, ["claim"])], [], [])  # noqa: E731
    dropped = []
    r = ps.rank_note("mu=0.430 Gamma=1.5459247877", pr, jargon=False, ontopic=True, dropped=dropped)
    assert r[0] == 12.0 and "Kari" in r[1] and dropped and dropped[0][0].startswith("[stacks")
    assert ps.rank_note("x", pr, jargon=False, ontopic=False)[0] == 80.0  # --keep-offtopic keeps it


def test_audit_note_of_its_own_paper_is_marked():
    """bradley "[literature...]" pin notes match the paper they pin (7 'related' rows of the 18 Dec judging)."""
    paper = {"citation": "Kevin Knight (2025) Collatz high cycles do not exist", "key": "k"}
    pr = lambda t, n=8: ([(paper, 65.0, ["claim"])], [], [])  # noqa: E731
    pin = "## [literature-b] Knight HAL original pin: Lemma3.3=Ellison\n\n<a id=...></a>"
    r = ps.rank_note(pin, pr, jargon=False, ontopic=True)
    assert r[0] == 65.0 and r[3].startswith("[audit of this paper")
    assert not ps.rank_note("## [compute] Knight-style table", pr, jargon=False)[3].startswith("[audit")  # not a literature note
    gu = {"citation": "Gu, Alex (2026) There are no Collatz m-cycles", "key": "g"}
    assert ps.rank_note("## [literature] Gu170 Table4 recomputed", lambda t, n=8: ([(gu, 70.0, ["c"])], [], []), jargon=False)[3].startswith("[audit")
    other = {"citation": "Lagarias (1985) The 3x+1 problem", "key": "l"}
    assert not ps.rank_note(pin, lambda t, n=8: ([(other, 40.0, ["c"])], [], []), jargon=False)[3].startswith("[audit")  # other paper


def test_one_paper_number_counts_once():
    """n-2f0e886c37: 1.253142, 1.2532 and 1.252977987 each 'matched' Caldin's abstract 1.253 and added 8 points apiece (87.5)."""
    from principia import corpus

    class Idx:
        def const_matches(self, consts):
            r = {"key": "cal", "citation": "Caldin (2026) Structural Gaps"}
            return [(r, c, "abstract", "1.253" if "." in c else c) for c in consts]

    hits = corpus.const_hits(Idx(), ["1.253142", "1.2532", "1.252977987", "7"])
    assert [h[3].split()[1] for h in hits] == ["1.253142", "7"]  # the integer is its own value
    assert hits[0][2] == 5 + 4 * 0.5  # weight follows the shorter side (1.253: four digits), not the note's nine


def test_sweep_ranks_literature_only_unless_asked(monkeypatch):
    """backlog #316: the sweep checks notes against literature; atlas/fc/stacks statements are searched only with --with-project."""
    from principia import corpus, unified
    monkeypatch.setattr(unified, "engine", lambda: "unified")
    seen = []
    monkeypatch.setattr(corpus, "unified_prior", lambda t, n=8, lit_only=False, min_sig=0: (seen.append(lit_only), ([], [], []))[1])
    ps.rank_note("x", jargon=False)
    ps.rank_note("x", jargon=False, lit_only=False)
    assert seen == [True, False]
    assert "--with-project" in ps.__doc__


def test_trim_swept_keeps_newest_by_created_at_not_hash_order():
    from principia import prior_sweep as ps
    done = {"zzz", "aaa", "mmm", "old"}
    created = {"zzz": 10, "aaa": 30, "mmm": 20}  # "old" has no date: oldest
    assert ps.trim_swept(done, created, cap=2) == ["aaa", "mmm"]
    assert ps.trim_swept(done, created, cap=10) == sorted(done)


def test_state_saved_every_25_notes_not_per_note(tmp_path, monkeypatch):
    notes = [{"id": f"n-{i:010d}", "author": "x", "title": "t", "created_at": 1_700_000_000_000 + i} for i in range(60)]
    calls = []
    real = ps.save_state
    monkeypatch.setattr(ps, "save_state", lambda s, p=None: (calls.append(len(s["swept"])), real(s, p)))
    ps.sweep(since_last=True, state_path=tmp_path / "s.json", search=lambda *a, **k: {"notes": notes},
             body_fn=lambda nid: "x", prior_fn=fake_prior, now=1_700_000_300, min_score=20, progress=0, tsv_path=tmp_path / "c.tsv")
    assert calls == [25, 50, 60]


def test_sweep_saves_each_notes_top_ids(tmp_path):
    # Sorbet331 (23 Dec): no raw top lists were saved, so a before/after comparison of two sweeps was impossible
    def prior_fn(text, n=8, min_sig=0):
        rows = [({"citation": f"P{i}", "key": f"W{i}"}, 50.0 - i, ["claim"]) for i in range(12)]
        return rows[:n], [], []

    sp, tp = tmp_path / "s.json", tmp_path / "c.tsv"
    ps.sweep(since_last=True, state_path=sp, search=search, body_fn=BODY.__getitem__, prior_fn=prior_fn,
             now=1_700_000_300, min_score=99, tsv_path=tp, jargon=False)
    lines = [json.loads(x) for x in Path(ps.top_path(tp)).read_text().splitlines()]
    assert len(lines) == 3 and lines[0]["top"] == [f"W{i}" for i in range(10)]


def test_known_boilerplate_is_downweighted_below_a_real_match():
    """#620: Tao 2022's figure-colour footnote and map definition, Lagarias' permutation wording and the Dvir-Liu '3x2m'
    hit outscored real matches. Down-weighted, but only the boilerplate: Tao's other statements keep their score."""
    tao = "Terence Tao (2022) Almost all orbits of the Collatz map attain almost bounded values"
    boiler = "claim ~ statement: ... consistent with the color choices in Figures 2, 3, 4."
    real = "claim ~ statement: ...Let f be any function with lim f(N) = +infinity."

    def prior(text, n=8):
        return [({"citation": tao}, 40.0, [boiler]), ({"citation": "Real (2020) Paper"}, 30.0, [real])], [], []

    got = ps.rank_note("a note", prior_fn=prior, jargon=False)
    assert (got[1], got[0]) == ("Real (2020) Paper", 30.0)
    assert ps.downweight(tao, [real]) == (1.0, "")
    assert ps.downweight("Zeev Dvir, Allen Liu (2019) Fourier and Circulant Matrices Are Not Rigid.", [real])[0] < 1
    lag = "Jeffrey C. Lagarias (1985) The 3 x + 1 Problem and its Generalizations."
    assert ps.downweight(lag, ["~ statement: The induced function is a permutation, and its order is a power of 2."])[0] < 1


def test_every_row_of_a_run_carries_its_run_id(tmp_path):
    """#620: the candidates file is cumulative, so a run's rows were only findable by counting from the end. A file
    written before the column existed gets the longer header; its old rows stay readable."""
    from principia import prior_fulltext as pf

    tp = tmp_path / "c.tsv"
    old = [c for c in ps.COLS if c != "run"]
    tp.write_text("\t".join(old) + "\n" + "\t".join("old" for _ in old) + "\n")
    rows, _, _, _ = run(tmp_path, min_score=20, tsv_path=str(tp))
    got = pf.read_tsv(tp)
    assert rows and {r["run"] for r in rows} == {"20231114T221820Z"}
    assert got[0]["note"] == "old" and got[0]["run"] == ""
    assert [r["run"] for r in got[1:]] == ["20231114T221820Z"] * len(rows)
    tops = [json.loads(line) for line in Path(ps.top_path(str(tp))).read_text().splitlines()]
    assert {t["run"] for t in tops} == {"20231114T221820Z"}
