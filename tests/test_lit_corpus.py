"""lit corpus + prior over a tiny fixture index (no network)."""
import json
from pathlib import Path

import pytest

from principia import corpus, lit

RECS = [
    {"key": "W1", "citation": "Jeffrey C. Lagarias (1985) The 3x+1 problem and its generalizations. Amer. Math. Monthly",
     "year": 1985, "refereed": "y", "ids": {"doi": "10.2307/2322189"}, "cited_by_count": 500,
     "abstract": "A survey of the 3x+1 problem.", "fulltext": "y", "library_key": "lag",
     "statements": [{"kind": "Theorem", "num": "D", "text": "The density constant is 0.9659066 for the Syracuse stopping time."}],
     "constants": ["0.9659066"]},
    {"key": "W2", "citation": "A. Petojevic, S. Tamura (2026) Coalescence of orbits for Collatz-type maps. arXiv",
     "year": 2026, "refereed": "preprint", "ids": {"arxiv": "2611.39424"}, "cited_by_count": 1,
     "abstract": "We study balanced coalescence for generalized Collatz maps.", "fulltext": "n",
     "statements": [{"kind": "Proposition", "num": "11.10", "text": "Under balanced coalescence the chain is absorbed almost surely."}],
     "constants": []},
    {"key": "W3", "citation": "X Y (2000) Unrelated ergodic theory. J", "year": 2000, "refereed": "y", "ids": {"oa": "W3"},
     "abstract": "Mixing of flows on manifolds.", "fulltext": "n", "statements": [], "constants": ["1.2345"]},
]


@pytest.fixture
def idx(tmp_path, monkeypatch):
    p = tmp_path / "INDEX.jsonl"
    p.write_text("\n".join(json.dumps(r) for r in RECS))
    lib = tmp_path / "lib" / "lag"
    lib.mkdir(parents=True)
    (lib / "text.txt").write_text("intro\nthe stopping time constant appears here\nend\n")
    monkeypatch.setenv("PRINCIPIA_CORPUS_INDEX", str(p))
    monkeypatch.setenv("PRINCIPIA_CORPUS_LIBRARY", str(tmp_path / "lib"))
    corpus._CACHE.clear()
    corpus._NOTED.clear()
    return p


def test_search_ranks_phrase_and_statement(idx):
    h = corpus.search_hits("balanced coalescence")
    assert h[0]["title"].startswith("A. Petojevic") and h[0]["kind"] == "Prop 11.10"
    assert all("ergodic" not in x["title"] for x in h)
    assert h[0]["id"] == "arXiv:2611.39424"


def test_missing_index(tmp_path, monkeypatch, capsys):
    monkeypatch.setenv("PRINCIPIA_CORPUS_INDEX", str(tmp_path / "none.jsonl"))
    assert corpus.run_lit("x", 3) == 1
    assert "corpus index not built" in capsys.readouterr().err
    with pytest.raises(lit.Unavailable):
        lit.src_corpus("x", 3, {})


def test_modes_and_fulltext(idx, capsys):
    corpus.run_lit("stopping time", 3, "fulltext")
    out = capsys.readouterr().out
    assert "Lagarias" in out and "text.txt:2" in out
    corpus.run_lit("stopping time", 3, "brief")
    assert len(capsys.readouterr().out.strip().splitlines()) == 1


def test_lit_main_corpus(idx, capsys):
    assert lit.main(["corpus", "balanced", "coalescence", "--long"]) == 0
    assert "Petojevic" in capsys.readouterr().out


def test_constants_tolerate_rounding():
    assert corpus.constants_of("we get 0.96590 and 1976 and 12") == ["0.96590"]
    assert corpus.num_match("0.96590", "0.9659066")
    assert corpus.num_match("0.9659066", "0.9659")
    assert not corpus.num_match("0.9670", "0.9659066")
    assert not corpus.num_match("0.5", "0.5")  # too few digits to mean anything


def test_short_decimals_are_not_constants():
    # backlog #272: 0.005 "agreed" with 0.004 (one unit of the shorter's last digit) and 0.614 with 0.6131, so one
    # deposit paper topped a sweep on 3-digit coincidences. Both sides need 4 significant digits.
    assert not corpus.num_match("0.005", "0.004")
    assert not corpus.num_match("0.009711", "0.010")
    assert not corpus.num_match("0.6131", "0.614")
    assert corpus.num_match("0.6131", "0.6131") and corpus.num_match("0.7925", "0.79248")
    assert corpus.sig_digits("0.006180") == 4 and corpus.sig_digits("1.5849") == 5


def test_const_matches_agree_with_a_full_scan(idx):
    ix = corpus.load()
    consts = ["0.96590", "0.9659066", "12345678", "1.5849", "0.84", "99999"]
    old = []
    for r in ix.recs:
        for c in consts:
            for where, v, vs in ix.pool(r):
                if corpus.num_match(c, vs):
                    old.append((r.get("key"), c, where, v))
                    break
    assert [(r.get("key"), c, w, v) for r, c, w, v in ix.const_matches(consts)] == old and old


def test_prior_free_text(idx, capsys):
    assert corpus.prior_main(["0.96590"]) == 0
    out = capsys.readouterr().out
    assert "Lagarias" in out and "constant 0.96590 matches Lagarias 1985 Thm D" in out
    assert "ergodic" not in out
    assert "coverage: searched" in out and "not searched: live sources" in out


def test_prior_text_says_why_the_notes_cache_failed_then_asks_the_api(monkeypatch, capsys):
    """#608: a broken notes cache used to fall through to the API silently (except: pass)."""
    from principia import api, notefetch
    def broken():
        raise RuntimeError("bad index")
    monkeypatch.setattr(notefetch, "load_index", broken)
    monkeypatch.setattr(api, "note", lambda nid: {"body": f"body of {nid}"})
    monkeypatch.setattr(corpus, "_NOTED", set())
    assert corpus.prior_text("n-abc123") == "body of n-abc123"
    assert "notes cache unreadable for n-abc123 (RuntimeError: bad index)" in capsys.readouterr().err


def test_prior_note_id(idx, monkeypatch, capsys):
    monkeypatch.setattr(corpus, "prior_text", lambda a: "We prove balanced coalescence gives absorption almost surely.")
    from principia import internal_prior
    shown = []  # the project-notes half has its own tests (test_internal_prior.py); here only that a note id reaches it
    monkeypatch.setattr(internal_prior, "show", lambda nid, n=5, **k: shown.append(nid) or [])
    assert corpus.prior_main(["n-abc123"]) == 0
    assert "Petojevic" in capsys.readouterr().out
    assert shown == ["n-abc123"]


# ---------------------------------------------------------------- FTS5 index (principia/corpus_fts.py)

BODY_A = ("Introduction.\n\nWe study orbits.\n\n" + ("Filler paragraph about nothing in particular. " * 40) + "\n\n"
          "The key constant is 0.9659 and it appears only in the body of this paper, never in the abstract.\n")
BODY_B = "Ergodic theory of flows.\n\nMixing is discussed at length here.\n"


@pytest.fixture
def fts(idx, tmp_path, monkeypatch):
    lib = tmp_path / "lib"
    (lib / "lag" / "text.txt").write_text(BODY_A)
    (lib / "erg").mkdir()
    (lib / "erg" / "text.txt").write_text(BODY_B)
    monkeypatch.delenv("PRINCIPIA_CORPUS_FTS", raising=False)
    return idx


def test_chunk_text_sizes_and_overlap():
    from principia import corpus_fts as cf
    ch = cf.chunk_text(BODY_A, size=300, overlap=50)
    assert len(ch) > 3 and all(len(c) <= 600 for c in ch)
    assert "0.9659" in ch[-1]
    assert cf.chunk_text("", 300, 50) == []


def test_build_fts_incremental(fts, tmp_path, capsys):
    from principia import corpus_fts as cf
    out = cf.fts_path(fts)
    assert out == fts.with_name("fts.sqlite")
    r = cf.build(fts, tmp_path / "lib", out, log=lambda *_: None)
    assert r["records"] == len(RECS) and r["files_new"] == 2 and r["chunks"] >= 2
    r2 = cf.build(fts, tmp_path / "lib", out, log=lambda *_: None)
    assert r2["files_new"] == 0 and r2["chunks"] == 0
    p = tmp_path / "lib" / "erg" / "text.txt"
    p.write_text(BODY_B + "\nmore text\n")
    r3 = cf.build(fts, tmp_path / "lib", out, log=lambda *_: None)
    assert r3["files_new"] == 1


def test_fts_search_sees_body_and_ranks(fts, tmp_path):
    before = corpus.search_hits("0.9659")  # pure-Python path: the number is only in the body
    assert before == []
    assert corpus.build_fts() == 0
    corpus._CACHE.clear()
    h = corpus.search_hits("0.9659")
    assert h and h[0]["title"].startswith("Jeffrey") and h[0]["kind"] == "text" and "0.9659" in h[0]["snippet"]
    h = corpus.search_hits("balanced coalescence")  # title/statement weights keep the old winner first
    assert h[0]["title"].startswith("A. Petojevic")
    assert all("ergodic" not in x["title"].lower() for x in h)


def test_fts_missing_falls_back(idx, monkeypatch):
    monkeypatch.setenv("PRINCIPIA_CORPUS_FTS", str(idx.parent / "nope.sqlite"))
    corpus._CACHE.clear()
    assert corpus._fts() is None
    assert corpus.search_hits("balanced coalescence")[0]["id"] == "arXiv:2611.39424"


# ---------------------------------------------------------------- #226: autobuild, public fallback, pagerank, hops, rebuild

PAPERS = ("rank\tkey\tcitation\tyear\trefereed\taccess\thop\tseed\tcited_by_count\tseeds_citing_or_cited\tdoi\tarxiv\tzenodo\turl"
          "\tin_corpus_cited_by\tin_corpus_cites\tpagerank\n"
          "1\tW1\tLagarias (1985) The 3x+1 problem\t1985\ty\tpdf:oa\t0\tTrue\t5\t1\t10.2307/2322189\t\t\thttps://doi.org/10.2307/2322189\t2\t0\t0.5\n"
          "2\tW2\tPetojevic (2026) Coalescence\t2026\tpreprint\tpdf:arxiv\t0\tTrue\t1\t1\t\t2611.39424\t\thttps://arxiv.org/abs/2611.39424\t0\t1\t0.1\n"
          "3\tW3\tX (2000) Ergodic\t2000\ty\tabstract-only:no-oa-link\t0\tFalse\t1\t1\t\t\t\thttps://openalex.org/W3\t0\t1\t0.01\n")
GRAPH = "from\tto\trelation\nW2\tW1\tcites\nW3\tW1\tcites\nW2\tW3\tcites\n"


@pytest.fixture
def full(tmp_path, monkeypatch, idx):
    (tmp_path / "papers.tsv").write_text(PAPERS)
    (tmp_path / "graph.tsv").write_text(GRAPH)
    corpus._CACHE.clear()
    return tmp_path


def test_autobuild_notice_and_fts(full, monkeypatch, capsys):
    monkeypatch.setenv("PRINCIPIA_CORPUS_AUTOBUILD", "1")
    fts = full / "fts.sqlite"
    assert not fts.exists()
    h = corpus.search_hits("balanced coalescence")
    assert fts.is_file() and "building fts.sqlite" in capsys.readouterr().err
    assert h[0]["title"].startswith("A. Petojevic")
    corpus.search_hits("balanced coalescence")
    assert "building" not in capsys.readouterr().err  # not rebuilt while fresh
    ix = full / "INDEX.jsonl"
    ix.write_text(ix.read_text() + "\n")  # content change -> signature differs
    corpus._CACHE.clear()
    corpus._NOTED.clear()
    corpus.search_hits("coalescence")
    assert "building fts.sqlite" in capsys.readouterr().err  # stale -> rebuilt


def test_public_fallback(tmp_path, monkeypatch, capsys):
    pub = tmp_path / "index_public.jsonl"
    pub.write_text("\n".join(json.dumps({k: v for k, v in r.items() if k not in ("statements", "constants")}) for r in RECS))
    monkeypatch.setenv("PRINCIPIA_CORPUS_INDEX", str(tmp_path / "INDEX.jsonl"))  # absent
    monkeypatch.setenv("PRINCIPIA_CORPUS_AUTOBUILD", "1")
    corpus._CACHE.clear()
    h = corpus.search_hits("balanced coalescence generalized")
    err = capsys.readouterr().err
    assert h[0]["title"].startswith("A. Petojevic") and "index_public.jsonl" in err
    assert not (tmp_path / "fts.sqlite").exists()  # no autobuild in public mode


def test_pagerank_boost_and_display(full):
    h = corpus.search_hits("3x+1 problem")
    assert h[0]["pr"] == 0.5 and "pr=0.5000" in corpus.fmt_hit(h[0], "brief")
    r = RECS[0]
    corpus.load()
    assert corpus.boosted(10.0, r) == pytest.approx(10 * 1.1)  # top paper: +10%
    assert corpus.boosted(10.0, RECS[2]) < 10 * 1.02
    assert corpus.boosted(10.0, {"key": "none"}) == 10.0


def test_hops(full, capsys):
    me, rows = corpus.hops("10.2307/2322189", "cited-by")
    assert me["key"] == "W1" and [r["key"] for r in rows] == ["W2", "W3"]  # by pagerank
    _, rows = corpus.hops("arXiv:2611.39424v2", "refs", sort="date")
    assert [r["key"] for r in rows] == ["W3", "W1"]  # by year, newest first: 2000 then 1985
    assert corpus.hops("nope", "refs")[0] is None
    assert corpus.run_hops("W1", "cited-by", "pagerank", 1) == 0
    out = capsys.readouterr().out
    assert "pr=0.1000" in out and "https://arxiv.org/abs/2611.39424" in out and "Ergodic" not in out
    assert corpus.run_hops("zzz", "refs", None, 5) == 1


def test_rebuild_dry_run(full, capsys):
    t = corpus.rebuild_targets()
    assert [(lk, s) for lk, s, _ in t] == [("oa-w1", "oa"), ("arxiv-2611.39424", "arxiv")]
    assert corpus.rebuild(dry_run=True) == 0
    out = capsys.readouterr().out
    assert "2 paper(s)" in out and "would fetch [arxiv] arxiv-2611.39424" in out
    (full / "lib" / "oa-w1").mkdir()
    (full / "lib" / "oa-w1" / "text.txt").write_text("x")
    assert len(corpus.rebuild_targets()) == 1


def test_prior_shows_pagerank(full, capsys):
    assert corpus.prior_main(["The", "density", "constant", "is", "0.9659066", "for", "the", "stopping", "time."]) == 0
    assert "pr=0.5000" in capsys.readouterr().out


# ---------------------------------------------------------------- #231: content signature, lock, atomic replace

def _hold_lock(path, secs, ready):
    import fcntl
    import time
    with open(path, "a") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        ready.set()
        time.sleep(secs)


@pytest.fixture
def sigenv(full, monkeypatch, tmp_path):
    monkeypatch.setenv("PRINCIPIA_CORPUS_AUTOBUILD", "1")
    cards = tmp_path / "cards.jsonl"
    cards.write_text('{"a": 1}\n')
    monkeypatch.setenv("PRINCIPIA_CARDS", str(cards))
    corpus._CACHE.clear()
    return full, cards


def test_signature_triggers_rebuild_only_on_change(sigenv, capsys):
    full, cards = sigenv
    corpus._fts()
    assert "building" in capsys.readouterr().err
    st, cur, due = corpus.fts_status()
    assert st == cur and not due
    corpus._CACHE.clear()
    corpus._fts()
    assert "building" not in capsys.readouterr().err  # unchanged: no rebuild
    old = (full / "fts.sqlite").stat().st_mtime_ns
    cards.write_text('{"a": 2}\n')  # cards change
    corpus._NOTED.clear()
    assert corpus.fts_status()[2]
    corpus._CACHE.clear()
    corpus._fts()
    assert "building" in capsys.readouterr().err and (full / "fts.sqlite").stat().st_mtime_ns != old
    # library change
    lib = corpus.library_dir()
    lib.mkdir(parents=True, exist_ok=True)
    (lib / "newpaper").mkdir(exist_ok=True)
    (lib / "newpaper" / "text.txt").write_text("hello body")
    assert corpus.fts_status()[2]
    assert corpus.fts_status_main() == 0
    assert "rebuild due" in capsys.readouterr().out


def test_no_tmp_files_after_build(sigenv):
    full, _ = sigenv
    assert corpus.build_fts() == 0
    left = sorted(p.name for p in full.iterdir() if p.name.startswith("fts.sqlite"))
    assert left == ["fts.sqlite", "fts.sqlite.lock"]


def test_locked_second_caller_uses_old_db(sigenv, capsys, monkeypatch):
    monkeypatch.setattr(corpus, "AUTOBUILD_WAIT", 0.3)  # production waits 2 s; the lock is held 3x longer than that
    import multiprocessing as mp
    import time
    full, cards = sigenv
    assert corpus.build_fts() == 0
    old = (full / "fts.sqlite").read_bytes()
    cards.write_text('{"a": 3}\n')
    ev = mp.Event()
    pr = mp.Process(target=_hold_lock, args=(str(full / "fts.sqlite.lock"), 1.2, ev))
    pr.start()
    try:
        assert ev.wait(10)
        t0 = time.time()
        assert corpus.build_fts(quiet=True, autobuild=True) == 0
        assert time.time() - t0 < 1.0  # waits its 0.3 s, not the 1.2 s hold
        assert "rebuild in progress; using previous index" in capsys.readouterr().err
        assert (full / "fts.sqlite").read_bytes() == old  # untouched, readable
        from principia import corpus_fts
        assert corpus_fts.Fts(full / "fts.sqlite").search(["coalescence"])
    finally:
        pr.join()
    assert corpus.build_fts(quiet=True) == 0  # lock free: rebuilds
    assert not corpus.fts_status()[2]


def test_locked_no_db_waits_then_builds(sigenv):
    import multiprocessing as mp
    full, _ = sigenv
    ev = mp.Event()
    pr = mp.Process(target=_hold_lock, args=(str(full / "fts.sqlite.lock"), 1.0, ev))
    pr.start()
    try:
        assert ev.wait(10)
        assert corpus.build_fts(quiet=True, autobuild=True) == 0  # no old db: waits for the lock, then builds
    finally:
        pr.join()
    assert (full / "fts.sqlite").is_file() and not corpus.fts_status()[2]


# ---------------------------------------------------------------- #260: tiers, self-citation, weighted PageRank

def _bp():
    import importlib.util
    sp = importlib.util.spec_from_file_location("build_public", Path(__file__).resolve().parent.parent / "work" / "corpus" / "build_public.py")
    m = importlib.util.module_from_spec(sp)
    sp.loader.exec_module(m)
    return m


def test_tier_regexes():
    bp = _bp()
    assert bp.tier_of("y", "A theorem on stopping times") == "A"
    assert bp.tier_of("preprint", "We formalize this in Lean 4 and check it") == "B"
    assert bp.tier_of("n", "Some heuristics") == "C"
    assert bp.tier_of("preprint", "The lean approach to counting") == "C"  # lowercase English word
    assert bp.tier_of("preprint", "A Complete Proof of the Collatz Conjecture") == "D"
    assert bp.tier_of("y", "In this article, we prove the Collatz conjecture.") == "D"
    assert bp.tier_of("preprint", "The Collatz Conjecture is True") == "D"
    # partial / hedged results are not D
    assert bp.tier_of("preprint", "A proof that no cycle of length 5 exists in the 3x+1 problem") == "C"
    assert bp.tier_of("preprint", "This is not a proof of the Collatz conjecture; we bound drift") == "C"
    assert bp.tier_of("preprint", "If the Collatz conjecture is true for all n below 2^68 then") == "C"
    assert bp.tier_of("preprint", "A proof of the Collatz conjecture for numbers below 2^68") == "C"
    for title in ("A Note on Circular Reasoning in a Claimed Proof of the Collatz Conjecture",
                  "A partial proof of the collatz conjecture",
                  "Did We Solve the Collatz Conjecture?",
                  "Collatz Conjecture Proof for Special Integer Subsets and a Unified Criterion",
                  "A Numerical Verification for Asymptotic Approach of the Collatz Conjecture",
                  "The Collatz 3n+1 Conjecture is Unprovable",
                  "Predictable trajectories and a possible pathway to the proof of the Collatz conjecture"):
        assert bp.tier_of("preprint", title) == "C", title
    # abstract matches need a first-person cue; title matches do not
    t = "Orbits (2026) Some study. We prove the Collatz conjecture by induction."
    assert bp.tier_of("preprint", t, title_len=len("Orbits (2026) Some study.")) == "D"
    t = "Orbits (2026) Some study. A previous attempt at the proof of the Collatz conjecture failed."
    assert bp.tier_of("preprint", t, title_len=len("Orbits (2026) Some study.")) == "C"


def test_author_normalisation():
    bp = _bp()
    assert bp.norm_author("Jeffrey C. Lagarias") == bp.norm_author("Lagarias, J.") == "lagarias j"
    assert bp.norm_author("José Ñandú") == "nandu j"
    assert bp.author_set([], "Riho Terras (1976) A stopping time. Acta") == {"terras r"}
    assert bp.author_set([], "") == set()


def test_self_citation_ring_does_not_lift_and_weighted_sums_to_one():
    bp = _bp()
    nodes = ["R1", "R2", "R3", "H", "X"]  # R* a ring by one author citing each other; H honestly cited by X
    edges = [("R1", "R2"), ("R2", "R3"), ("R3", "R1"), ("X", "H")]
    auth = {"R1": {"keeble a"}, "R2": {"keeble a"}, "R3": {"keeble a", "z"}, "H": {"h h"}, "X": {"x x"}}
    clean = [(a, b) for a, b in edges if not (auth[a] & auth[b])]
    assert clean == [("X", "H")]
    w = {k: bp.TIER_WEIGHT["C"] for k in nodes}
    plain = bp.pagerank_weighted(nodes, edges, w)
    after = bp.pagerank_weighted(nodes, clean, w)
    assert sum(after.values()) == pytest.approx(1.0) and sum(plain.values()) == pytest.approx(1.0)
    assert after["R1"] == pytest.approx(after["X"]) and after["H"] > after["R1"]
    assert plain["R1"] > after["R1"]
    # a full-proof claimant's citation passes almost nothing on
    w2 = dict(w, X=bp.TIER_WEIGHT["D"])
    assert bp.pagerank_weighted(nodes, clean, w2)["H"] < after["H"]


def test_fmt_hit_tier_and_flag():
    h = {"title": "T", "refereed": "preprint", "id": "u", "tier": "C", "pr": 0.0, "kind": "", "snippet": ""}
    assert "| preprint, tier C |" in corpus.fmt_hit(h, "brief")
    assert "CLAIMS FULL PROOF" in corpus.fmt_hit(dict(h, tier="D", claims_full_proof=True), "brief")


def test_parent_row_does_not_carry_its_statements(idx, tmp_path, monkeypatch):
    """A long statement list in the paper's own fts row lengthens it and sinks the paper in bm25 (library_link made
    Lagarias 1985 fall from 2 to 6); the statements stay searchable as their own records, named after the paper."""
    from principia import unified
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(tmp_path / "u.sqlite"))
    unified.build(only=["corpus"], log=lambda *_: None)
    ix = unified.Index()
    try:
        works = ix.search("density", 5, {"kind": "work"})
        assert "corpus:W1" not in [h["id"] for h in works]  # only a statement holds "density"
        stm = [h for h in ix.search("density", 5, {"kind": "statement"})]
        assert stm and stm[0]["parent_title"].startswith("Lagarias 1985")
    finally:
        ix.close()


def test_ids_are_not_constants_and_ocr_junk_statements_are_flagged():
    from principia import corpus
    got = corpus.constants_of("arXiv:0910.1944, 2603.11066, doi 10.4236/ijcm.2013.1, Zbl 0567.10006, hal-01234567, "
                              "gamma = 0.6180339 and 1.5849625, N = 123456, 1909.03562v2")
    assert got == ["0.6180339", "1.5849625", "123456"]
    assert corpus.constants_of("the 1.5849625 constant, in 1909.0356") == ["1.5849625"]
    # Applegate-Lagarias 1995 I "Conjecture B": OCR'd fraction bars; and glued words
    assert corpus.junk_statement("For each a (mod 3), nk (a)= k( 1 + o( 1 ) ) 3 4 _ _ as k -> inf (1.5) For a not in a cycle")
    assert corpus.junk_statement("ImpossibilityofamonotonesinglestridestrongLyapunovfunction LetW beastrictlyincreasingfunctionfromtheoddpositiveintegers Thentheredoesnotexistanymonotonestrongfunction Proofbycontradictionusingtheparityvectorofthewords ofthisform a b c d e f g")
    assert not corpus.junk_statement("For each a not 0 mod 3 there is a positive constant ca such that pi_a(x) >= ca x for all x >= a, and max_value(k) holds")


# ---------------------------------------------------------------- #319: FTS vs pure-Python `prior` scores

def test_prior_score_is_capped_per_claim_in_both_paths(fts):
    """The 28.8 vs 43.2 gap of #319 (= 6 vs 9 times the 4.8 cap): `prior` adds min(score, 12) * 0.4 per claim in which a paper is in
    the claim's top 3, so a total is a count of capped claim hits and moves in steps of 4.8 when the two rankers (FTS bm25 vs plain
    BM25) put a paper in the top 3 of a different number of claims. Not a scale bug: per claim neither path can exceed the cap."""
    text = ("We prove that under balanced coalescence the chain is absorbed almost surely. "
            "We prove that balanced coalescence for generalized Collatz maps holds. "
            "We prove that coalescence of orbits for Collatz-type maps is balanced.")
    plain, c0, claims = corpus.prior(text, 3)  # no fts.sqlite yet: the pure-Python path
    assert corpus.build_fts() == 0
    corpus._CACHE.clear()
    with_fts, _, claims2 = corpus.prior(text, 3)
    assert claims == claims2 and len(claims) >= 2
    for rows in (plain, with_fts):
        assert rows and rows[0][0]["key"] == "W2"  # the obvious paper wins in both
        assert rows[0][1] <= 0.4 * 12 * len(claims) + 1e-9  # at most the cap per claim
        assert all(len(set(r[2])) == len(r[2]) for r in rows)
