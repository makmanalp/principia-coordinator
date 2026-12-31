"""principia/unified.py: the unified typed index (build, fold, filters, dedupe, ids, signals, ranking, live merge)."""
import json
import os  # noqa: F401
import sqlite3
import time

import pytest

from principia import textfold, unified as U
from principia.litsrc.base import record


def _paper(nid, title, text="", doi=None, src="corpus", date="1995", **kw):
    links = [("same_as", f"doi:{doi}")] if doi else []
    return record(src, nid, "work", "paper", trust="refereed", title=title, text=text, date=date, links=links, **kw)


def _topic_index(tmp_path, records) :
    b = U.Builder(tmp_path / "u.sqlite", log=lambda m: None)
    for r in records:
        b.insert(r)
    for i in range(20):  # other records, so that the query words are rare enough to carry a score
        b.insert(_paper(f"F{i}", f"A. Other (2001) Filler {i}", "nothing to see " * 5))
    b.stats = b.regroup()
    b.close()
    return tmp_path / "u.sqlite"


def test_pa_pair_is_one_hit_and_ai_written_pages_stay_under_the_paper(tmp_path, monkeypatch):
    """21 Dec: pa:sources/x and pa:formalizations/x, titled with the query's words, both outranked Wirsching 2003."""
    title = "positive lower density collatz predecessors"
    pages = [record("pa", f"{k}/{title.replace(' ', '-')}", "work", "webpage", trust="ai-written", local_only=True,
                    title=title) for k in ("sources", "formalizations")]
    paper = _paper("W", "G. Wirsching (2003) On positive predecessor density in 3n+1 dynamics",
                   "Positive lower density of the collatz predecessors of a given number. " * 2)
    paper["trust"] = "refereed"
    path = _topic_index(tmp_path, [paper, *pages])
    q = "Collatz positive lower density predecessors"
    hits = U.local_search(q, 5, path=path)[0]
    assert [h["id"] for h in hits] == ["corpus:W", "pa:formalizations/" + title.replace(" ", "-")]
    assert hits[1]["also"] == ["pa:sources/" + title.replace(" ", "-")]
    monkeypatch.setattr(U, "LOWTRUST_NEAR", 0.0)  # off: the page leads again (so the cap is what holds it)
    assert U.local_search(q, 5, path=path)[0][0]["id"].startswith("pa:")


def test_a_record_with_every_query_word_gets_the_coordination_bonus(tmp_path, monkeypatch):
    """21 Dec: a title sharing "spectral radius" edged out the paper with all six words of the query."""
    q = "Collatz-Wielandt formula tensor spectral radius"
    path = _topic_index(tmp_path, [_paper("ALL", "A (2025) Tensors", "Collatz Wielandt formula tensor spectral radius"),
                                   _paper("PART", "B (2026) Spectral radius", "Collatz Wielandt spectral radius")])
    score = lambda: {h["id"]: h["score"] for h in U.local_search(q, 5, path=path)[0]}  # noqa: E731
    on = score()
    monkeypatch.setattr(U, "COORD", 0.0)
    off = score()
    assert on["corpus:ALL"] == pytest.approx(off["corpus:ALL"] * 1.02, rel=1e-3)
    assert on["corpus:PART"] == off["corpus:PART"]


@pytest.fixture
def ix(tmp_path, monkeypatch):
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(tmp_path / "u.sqlite"))
    b = U.Builder(tmp_path / "u.sqlite", log=lambda m: None)
    recs = [
        _paper("W1", "Jeffrey C. Lagarias (1985) The 3 x + 1 Problem and its Generalizations. Amer. Math. Monthly",
               "A survey of the problem.", doi="10.1080/00029890.1985.11971528"),
        _paper("W2", "Someone (2024) Generic preprint on iterations. arXiv", "iterations " * 50),
        _paper("C1", "The 3x+1 Problem and its Generalizations", src="ccc", doi="10.1080/00029890.1985.11971528",
               date="1985"),
        _paper("W3", "A. Author (2020) Bounds for the Collatz-Wielandt formula. Linear Algebra Appl",
               "Collatz-Wielandt numbers of nonnegative tensors."),
        record("stacks", "01ZM", "statement", "lemma", trust="reviewed", title="limits-lemma-descend",
               text="descend finite presentation", local_only=True),
        record("notes", "n-0123456789", "internal", "note", trust="unreviewed", title="Our note on 3n+1",
               text="We cite doi:10.1080/00029890.1985.11971528 here.", local_only=True),
    ]
    recs[-1]["ids"] = {"principia": ["n-0123456789"]}
    recs[-1]["mentions"] = {"doi": ["10.1080/00029890.1985.11971528"]}
    for r in recs:
        b.insert(r)
    body = tmp_path / "text.txt"
    body.write_text("iterations of a generic map. " * 400)
    b.add_body("corpus:W2", str(body))
    b.stats = b.regroup()
    b.close()
    i = U.Index(tmp_path / "u.sqlite")
    i.build_stats = b.stats
    yield i
    i.close()


@pytest.mark.parametrize("q", ["3x+1 generalizations", "3n+1 generalizations", "$3X+1$ generalizations",
                               "3\U0001d465+1 generalizations"])
def test_map_spellings_fold_to_one_token(ix, q):
    hits = ix.search(q, 3, {"source": "corpus"})
    assert hits and hits[0]["id"] == "corpus:W1"


def test_canon():
    assert textfold.canon("The 3 x + 1 map") == "the  3xp1  map"
    assert textfold.canon("(3m+1)/2 and 3x−1") == "( 3xp1 )/2 and  3xm1 "
    assert "3xp1" not in textfold.canon("2^k3x+1")
    for x in ("The floor-√3 map", r"$\lfloor n\sqrt{3}\rfloor$", "floor of the square root of 3"):
        assert "sqrt" in textfold.canon(x).split(), x
    assert "sqrt" not in textfold.canon("squares rooted at 3")
    assert "proetale" in textfold.fts_text("Pro-Étale")


def test_filters_and_collapse(ix):
    assert {h["kind"] for h in ix.search("generalizations note", 10, {"kind": "internal"})} == {"internal"}
    assert ix.search("descend", 5, {"trust": "reviewed"})[0]["id"] == "stacks:01ZM"
    assert ix.search("descend", 5, {"source": "corpus,notes"}) == []
    assert all(h["quality"] >= 0.6 for h in ix.search("generalizations", 10, {"min_quality": 0.6}))


def test_same_as_group_merges_sources(ix):
    assert ix.build_stats["groups"] == 1
    h = ix.search("3x+1 generalizations", 5, {"kind": "work"})[0]
    assert set(h["sources"]) == {"corpus", "ccc"}


def test_off_sense_is_a_signal_not_a_drop(ix):
    h = [h for h in ix.search("Collatz-Wielandt", 5) if h["id"] == "corpus:W3"][0]
    assert h["signals"]["off_sense"] == "Collatz-Wielandt" and "other sense: Collatz-Wielandt" in h["red_flags"]
    assert h["quality"] < 0.3
    assert ix.search("Collatz-Wielandt", 5, {"no_offsense": True, "source": "corpus"}) == []


def test_lookup_ids_and_mentions(ix):
    hits = ix.lookup("doi", "10.1080/00029890.1985.11971528")
    ids = [h["id"] for h in hits] + [a for h in hits for a in h.get("also", [])]
    assert "corpus:W1" in ids and "ccc:C1" in ids
    assert [h["snippet_label"] for h in hits if h["id"] == "notes:n-0123456789"] == ["mentions"]
    assert ix.lookup("principia", "n-0123456789")[0]["id"] == "notes:n-0123456789"


def test_body_term_is_capped(ix):
    """A long body repeating a query word adds at most W_BODY * BODY_CAP to the record score."""
    h = ix.search("iterations generic", 5)
    w2 = [x for x in h if x["id"] == "corpus:W2"][0]
    assert w2["text_score"] is not None and w2["snippet_label"] in ("text", "")
    assert U.W_BODY * 1e9 / (1 + 1e9 / U.BODY_CAP) <= U.W_BODY * U.BODY_CAP + 1e-6


def test_body_bm25_is_not_zero(ix):
    """#296: the body table was detail=column, where bm25() is 0 for every row, so body text never counted in search."""
    sc = ix.body_scores(["iterations", "generic"], {}, 10)
    assert sc and all(v[0] > 0 for v in sc.values())
    sql = ix.db.execute("SELECT sql FROM sqlite_master WHERE name='body'").fetchone()[0]
    assert "detail=column" not in sql
    assert ix.db.execute("SELECT count(*) FROM body WHERE body MATCH ?", ('"generic map"',)).fetchone()[0] > 0  # phrases work


def test_local_search_and_hint(ix, monkeypatch):
    hits, ran, hidden, hint = U.local_search("doi:10.1080/00029890.1985.11971528", 5, path=ix.path)
    assert hits and ran.get("corpus") == 1
    hits, ran, hidden, hint = U.local_search("generalizations", 1, path=ix.path)
    assert len(hits) == 1 and sum(ran.values()) >= 2


def test_incremental_skip(tmp_path, monkeypatch):
    p = tmp_path / "u.sqlite"
    recs = [record("sc", "a", "statement", "conjecture", title="Some conjecture", text="t")]
    monkeypatch.setattr(U.Builder, "records_of", lambda self, name: list(recs))
    b = U.Builder(p, log=lambda m: None)
    assert b.sync_source("sc")["changed"] is True
    assert b.sync_source("sc")["changed"] is False
    recs.append(record("sc", "b", "statement", "conjecture", title="Another", text="u"))
    r = b.sync_source("sc")
    assert r["changed"] is True and r["records"] == 2
    b.close()
    assert U.available(p) is True
    assert U.available(tmp_path / "none.sqlite") is False


def test_merge_live_one_list(ix):
    local = ix.search("3x+1 generalizations", 2)
    live = [{"source": "arxiv", "title": "The 3x+1 problem and its generalizations", "abstract": "", "snippet": ""},
            {"source": "crossref", "title": "Unrelated topic", "abstract": "", "snippet": ""}]
    out = U.merge_live("3x+1 generalizations", local, live, path=ix.path)
    assert [h for h in out if h.get("live")][0]["title"].startswith("The 3x+1")
    assert out[-1]["title"] == "Unrelated topic" and out[-1]["score"] == 0
    assert live[0]["trust"] == "preprint" and live[0]["record_kind"] == "work"


def test_chunk_spans_cover_text():
    t = ("word " * 1000).strip()
    sp = U.chunk_spans(t)
    assert sp[0][0] == 0 and sp[-1][0] + sp[-1][1] == len(t)
    assert all(ln <= U.CHUNK for _, ln in sp)


def test_match_expr_splits_tokenizer_joined_terms():
    # "erdos_1" used to become a quoted phrase, which fails on the detail=column body table and emptied the search
    from principia import unified as u
    assert u.match_expr(["erdos_1"]) == '("erdos" AND "1")'
    assert u.match_expr(["collatz", "pro"]) == '"collatz" OR "pro"'
    assert u.match_expr(["a_b", "c"], phrase=True) == '"a_b c"'


# ---------------------------------------------------------------------- ranking round 2: claims, venues, status pins
def _row(tier="A", cbo=0, pr=0.0):
    return {"tier": tier, "pagerank": pr, "pagerank_plain": pr, "in_corpus_cited_by_others": cbo, "in_corpus_cited_by": cbo,
            "in_corpus_cites": 1, "cited_by_count": cbo, "machine_checked": "False", "claims_full_proof": "False"}


@pytest.fixture
def cix(tmp_path, monkeypatch):
    """A claimant at a 'refereed' low-bar venue, its ccc twin, a legit landmark, a figshare deposit, a statement."""
    p = tmp_path / "c.sqlite"
    papers = {"K1": _row(cbo=0), "T1": _row(cbo=200, pr=1.0), "S1": _row(cbo=3), "F1": _row(cbo=0)}
    monkeypatch.setattr(U.Builder, "papers", lambda self: (papers, 1.0))
    b = U.Builder(p, log=lambda m: None)
    recs = [
        _paper("K1", "A. Claimant (2024) Proof of the Collatz Conjecture Using Logical Approaches. Advances in Pure "
               "Mathematics", "Almost 100 years ago the Collatz problem was introduced. Numerical tests.",
               doi="10.4236/apm.2024.1", extra={"doi": "10.4236/apm.2024.1"}),
        _paper("CK", "Proof of the Collatz Conjecture Using Logical Approaches", src="ccc", doi="10.4236/apm.2024.1"),
        _paper("T1", "T. Tao (2022) Almost all orbits of the Collatz map attain almost bounded values. Forum Math Pi",
               "The Collatz conjecture asserts that every orbit reaches 1.", doi="10.1017/fmp.2022.8",
               extra={"doi": "10.1017/fmp.2022.8", "seed": True}),
        _paper("CT", "Almost all orbits of the Collatz map attain almost bounded values", src="ccc",
               doi="10.1017/fmp.2022.8"),
        _paper("S1", "D. Solow (2023) Half an Induction Proof of the Collatz Conjecture. College Math J",
               "A partial induction proof of the Collatz conjecture."),
        _paper("F1", "B. Depositor (2021) Notes on the Collatz conjecture. Figshare", "Collatz conjecture notes.",
               doi="10.6084/m9.figshare.9", extra={"doi": "10.6084/m9.figshare.9"}),
        record("corpus", "K1#1", "statement", "theorem", trust="refereed", title="Theorem 1",
               text="Every Collatz orbit reaches one: the proof of the Collatz conjecture.",
               links=[("part_of", "corpus:K1")], local_only=True),
    ]
    for r in recs:
        b.insert(r)
    b.regroup()
    b.close()
    i = U.Index(p)
    yield i
    i.close()


def _get(ix, rid):
    return ix.hit(ix.db.execute("SELECT * FROM records WHERE id=?", (rid,)).fetchone(), 0.0)


def test_claim_flag_any_tier_and_venue(cix):
    k = _get(cix, "corpus:K1")
    assert k["signals"]["claims_full_proof"] and k["signals"]["tier"] == "D" and k["signals"]["tier_build"] == "A"
    assert k["signals"]["venue"] == "low-bar" and "claims full proof" in k["red_flags"]
    assert _get(cix, "ccc:CK")["signals"]["claims_full_proof"]  # its own title claims too
    assert not _get(cix, "corpus:S1")["signals"]["claims_full_proof"]  # "Half an ... proof": hedged


def test_group_and_statement_share_the_papers_signals(cix):
    t, ct = _get(cix, "corpus:T1"), _get(cix, "ccc:CT")
    assert ct["signals"]["grp_quality"] == t["quality"] and ct["quality"] == t["quality"] > U.TRUST_Q["curated"]
    st = _get(cix, "corpus:K1#1")
    assert st["signals"]["grp_claims"] and st["quality"] == _get(cix, "corpus:K1")["quality"]
    assert U.demotion(cix.db.execute("SELECT signals FROM records WHERE id='corpus:K1#1'").fetchone()[0]) == U.CLAIM_W


def test_claim_query_pins_status_and_demotes_claimants(cix):
    hits = cix.search("proof of the Collatz conjecture", 10)
    assert hits[0]["id"] == "corpus:T1" and hits[0]["snippet_label"] == "status"
    ids = [h["id"] for h in hits]
    pos = {r: i for i, h in enumerate(hits) for r in [h["id"]] + h["also"]}
    assert pos["corpus:S1"] < pos["corpus:K1"]  # the literal title match no longer leads
    assert len(ids) == len(set(ids))
    named = cix.search("Claimant logical approaches Collatz", 3)  # named: no pins, still found first
    assert named[0]["id"] == "corpus:K1" and named[0]["snippet_label"] != "status"


def test_repository_deposit_is_not_refereed(cix):
    assert _get(cix, "corpus:F1")["signals"]["tier"] == "C" and _get(cix, "corpus:F1")["signals"]["venue"] == "repository"


def test_lean_names_as_words():
    assert U.lean_words("AlgebraicGeometry.eq_genericPoint_iff_finite_fibre").startswith(
        "algebraic geometry eq generic point iff finite fibre")
    assert "if and only if" in U.lean_words("foo_iff_bar")
    assert U.lean_extra("collatz_conjecture_of_le_two_pow_71") == "less equal power"  # no doubled snake words
    assert U.path_words("FormalConjectures/ErdosProblems/394.lean") == "erdos problems 394"


def test_stacks_decl_found_by_its_tags_statement(tmp_path):
    tag = record("stacks", "02NX", "statement", "lemma", trust="reviewed", title="morphisms-lemma-finite-degree",
                 text="A point is the generic point if and only if its fibre is finite.", local_only=True,
                 links=[("formalized_by", "stacks:lean:AG.eq_genericPoint_iff_finite_fibre")])
    decl = record("stacks", "lean:AG.eq_genericPoint_iff_finite_fibre", "formal", "decl", trust="unreviewed",
                  title="AG.eq_genericPoint_iff_finite_fibre", links=[("formalizes", "stacks:02NX")],
                  extra={"lean_name": "AG.eq_genericPoint_iff_finite_fibre", "module": "AG.Morphisms.QuasiFinite"})
    other = record("stacks", "0559", "statement", "lemma", trust="reviewed", title="lemma-generic-fibre",
                   text="generic fibre geometrically irreducible", local_only=True)
    stmts = {}
    U.Builder.link_stacks([tag, decl, other], stmts)
    assert "generic point" in stmts["stacks:lean:AG.eq_genericPoint_iff_finite_fibre"][0]
    assert "generic point" in tag["_fts_tags"]
    b = U.Builder(tmp_path / "s.sqlite", log=lambda m: None)
    for r in (tag, decl, other):
        b.insert(r, "\n".join(stmts.get(r["id"], [])))
    b.close()
    ix = U.Index(tmp_path / "s.sqlite")
    hits = ix.search("generic point iff finite fibre Lean", 5, {"kind": "formal"})
    assert hits and hits[0]["id"] == "stacks:lean:AG.eq_genericPoint_iff_finite_fibre"
    assert "point is the generic" not in (hits[0]["snippet"] or "")  # the GFDL statement is indexed, not stored
    ix.close()


def test_prior_weight_breaks_cap_ties():
    from principia import corpus
    assert corpus.prior_weight(10) == pytest.approx(4.0)
    assert abs(corpus.prior_weight(12) - 4.8) < 1e-9 and 4.8 < corpus.prior_weight(20) < corpus.prior_weight(30)


def test_lean_in_query_prefers_formal_records(tmp_path, monkeypatch):
    recs = [record("notes", "n-1", "note", "finding", trust="unreviewed", title="batch 71 duplicate check statement",
                   text="statement below 71 holds, Collatz conjecture batch"),
            record("fc", "F/Collatz.lean:collatz_le_two_pow_71", "formal", "decl", trust="curated",
                   title="collatz_le_two_pow_71", text="the Collatz conjecture holds for n below 2^71",
                   extra={"lean_name": "collatz_le_two_pow_71"})]
    b = U.Builder(tmp_path / "l.sqlite", log=lambda m: None)
    for r in recs:
        b.insert(r, "")
    b.close()
    ix = U.Index(tmp_path / "l.sqlite")
    q = "Lean statement that the Collatz conjecture holds below 2^71"
    monkeypatch.setattr(U, "LEAN_INTENT", 0.0)
    plain = [h["id"] for h in ix.search(q, 5)]
    monkeypatch.setattr(U, "LEAN_INTENT", 5.0)
    assert ix.search(q, 5)[0]["source"] == "fc"
    assert ix.search(q, 5, {"kind": "note"})[0]["source"] == "notes"  # an explicit kind filter wins
    assert len(plain) == 2
    ix.close()


# ---------------------------------------------------------------------- ranking round 3
def test_retraction_notice_joins_its_twin_and_stays_a_flag(tmp_path, monkeypatch):
    p = tmp_path / "r.sqlite"
    monkeypatch.setattr(U.Builder, "papers", lambda self: ({"R1": _row()}, 1.0))
    b = U.Builder(p, log=lambda m: None)
    b.insert(_paper("R1", "Paul S. Bruckman (2008) RETRACTED ARTICLE: A proof of the Collatz conjecture. Int J Math Ed",
                    date="2008"))
    b.insert(_paper("BR", "A proof of the Collatz conjecture", src="ccc", date="2008", authors=["Paul S. Bruckman"]))
    b.regroup()
    b.close()
    ix = U.Index(p)
    r, c = _get(ix, "corpus:R1"), _get(ix, "ccc:BR")
    assert r["grp"] == c["grp"] and r["grp_weak"]
    assert "retracted" in r["red_flags"] and "retracted" in c["red_flags"] and r["signals"]["retracted"]
    assert r["signals"]["claims_full_proof"]  # judged on the title without the notice
    assert len(ix.search("Bruckman proof Collatz conjecture", 10)) == 1
    ix.close()


def test_high_quality_pool_reaches_a_strong_paper_beyond_the_main_pool(tmp_path, monkeypatch):
    p = tmp_path / "h.sqlite"
    papers = {f"N{i}": _row(tier="C") for i in range(12)}
    papers["T1"] = _row(cbo=40, pr=1.0)
    monkeypatch.setattr(U.Builder, "papers", lambda self: (papers, 1.0))
    b = U.Builder(p, log=lambda m: None)
    for i in range(12):
        b.insert(_paper(f"N{i}", f"N. Noise{i} (2026) Collatz conjecture Collatz conjecture note {i}. Zenodo",
                        "Collatz conjecture " * 3))
    b.insert(_paper("T1", "T. Tao (2022) Almost all orbits of the Collatz map attain almost bounded values. Forum Math Pi",
                    "Every orbit of the Collatz map is studied; logarithmic density.", extra={"seed": True}))
    b.regroup()
    b.close()
    ix = U.Index(p)
    assert _get(ix, "corpus:T1")["signals"]["tier"] == "A"
    monkeypatch.setattr(U, "HQ_K", 0)
    assert "corpus:T1" not in [h["id"] for h in ix.search("Collatz conjecture", 20, pool=5)]
    monkeypatch.setattr(U, "HQ_K", 300)
    assert "corpus:T1" in [h["id"] for h in ix.search("Collatz conjecture", 20, pool=5)]
    ix.close()


def test_decimal_in_query_matches_as_written(tmp_path):
    p = tmp_path / "d.sqlite"
    b = U.Builder(p, log=lambda m: None)
    b.insert(record("sc", "a", "statement", "conjecture", title="Counting integers",
                    text="at least 84 integers below x and 0 exceptions reach one"))
    b.insert(record("sc", "b", "statement", "conjecture", title="Counting integers",
                    text="at least x^{0.84} integers below x reach one"))
    b.close()
    ix = U.Index(p)
    assert ix.search("at least x^0.84 integers reach one", 2)[0]["id"] == "sc:b"
    ix.close()


def test_free_claims_when_no_claim_marker():
    from principia import corpus
    t = "No nontrivial cycle consists of one increasing run followed by one decreasing run."
    assert corpus.claims_of(t) == [] and corpus.free_claims(t) == [t]
    assert corpus.free_claims("ok. too short") == []


# ---------------------------------------------------------------------- live hits: credibility, twins, year window (#287)
def test_merge_live_flags_venue_claims_and_notices(ix):
    live = [{"source": "crossref", "title": "A complete proof of the Collatz conjecture", "doi": "10.4236/jamp.2020.1",
             "snippet": "Journal of Applied Mathematics and Physics", "abstract": ""},
            {"source": "openalex", "title": "Collatz notes", "doi": "10.5281/zenodo.123", "snippet": "Zenodo (CERN)",
             "abstract": ""},
            {"source": "crossref", "title": "RETRACTED ARTICLE: Collatz notes two", "doi": "10.1007/x", "snippet": "Springer",
             "abstract": ""},
            {"source": "arxiv", "title": "Honest bounds for 3x+1 generalizations", "arxiv": "2001.00001", "snippet": "", "abstract": ""}]
    U.merge_live("3x+1 generalizations", [], live, path=ix.path)
    a, b, c, d = live
    assert "claims full proof" in a["red_flags"] and "venue: low-bar publisher" in a["red_flags"] and a["trust"] == "unreviewed"
    assert b["signals"]["venue"] == "repository" and b["trust"] == "preprint" and not b.get("red_flags")
    assert c["red_flags"] == ["retracted"]
    assert not d.get("red_flags") and d["trust"] == "preprint"
    assert a["score"] < d["score"] or a["score"] == 0


def test_merge_live_drops_twin_of_local_card_without_ids(ix):
    local = [{"source": "ccc", "title": "Exact Synchronized Coalescence Clocks and Peak-Envelope Transfer for a Positive Family",
              "ids": {}, "sources": ["ccc"], "score": 5.0}]
    live = [{"source": "ccc", "title": "Exact Synchronized Coalescence Clocks and Peak-Envelope Transfer for a Posi",
             "abstract": "", "snippet": ""},
            {"source": "arxiv", "title": "Something else entirely about Collatz", "abstract": "", "snippet": ""}]
    out = U.merge_live("coalescence clocks", local, live, path=ix.path)
    assert [h["title"][:10] for h in out if h.get("live")] == ["Something "]
    assert len(out) == 2


def test_years_filter_in_local_search(ix):
    hits, *_ = U.local_search("generalizations iterations", 10, {"years": (1980, 1990)})
    assert hits and all(1980 <= int(h["date"][:4]) <= 1990 for h in hits)
    none, *_ = U.local_search("generalizations iterations", 10, {"years": (2030, None)})
    assert none == []


def test_id_lookup_shows_the_refereed_record_with_its_ccc_twin_joined(ix):
    hits = ix.lookup("doi", "10.1080/00029890.1985.11971528")
    first = hits[0]
    assert first["id"] == "corpus:W1" and first["trust"] == "refereed"
    assert first["sources"] == ["corpus", "ccc"] and first["also"] == ["ccc:C1"]
    assert [h["id"] for h in hits].count("ccc:C1") == 0


def test_statement_hits_name_their_paper(tmp_path):
    b = U.Builder(tmp_path / "s.sqlite", log=lambda m: None)
    b.insert(_paper("W9", "Terence Tao (2022) Almost all orbits of the Collatz map attain almost bounded values. Forum Math Pi",
                    "abstract"))
    st = record("corpus", "W9#5.2", "statement", "lemma", trust="refereed", title="Lemma 5.2",
                text="the density of exceptional starting values is small", links=[("part_of", "corpus:W9")], local_only=True)
    b.insert(st)
    b.regroup()
    b.close()
    ix = U.Index(tmp_path / "s.sqlite")
    h = [h for h in ix.search("density exceptional starting values", 5, {"kind": "statement"}) if h["kind"] == "statement"][0]
    assert h["parent_title"].startswith("Tao 2022: Almost all orbits")
    assert "(in Tao 2022: Almost all orbits" in U.fmt_hit(h)
    ix.close()


def test_short_cite():
    c = U.short_cite("Jeffrey C. Lagarias (1985) The 3x+1 problem. Amer. Math. Monthly")
    assert c.startswith("Lagarias 1985: The 3x+1 problem")


def test_statement_collapses_into_its_papers_twin_group_and_corpus_heads_it(tmp_path):
    """The group root is the ccc card (smallest id): the paper must not show twice (card + its statement) and the
    refereed corpus record, not the card, labels the hit."""
    b = U.Builder(tmp_path / "t.sqlite", log=lambda m: None)
    doi = "10.1017/fmp.2022.8"
    b.insert(_paper("Tao2022", "Almost all orbits of the Collatz map attain almost bounded values", src="ccc", doi=doi,
                    date="2022"))
    b.insert(_paper("W9", "Terence Tao (2022) Almost all orbits of the Collatz map attain almost bounded values. Forum Math Pi",
                    "abstract", doi=doi, date="2022"))
    b.insert(record("corpus", "W9#1.3", "statement", "theorem", trust="refereed", title="Theorem 1.3",
                    text="almost all orbits of the Collatz map attain almost bounded values", links=[("part_of", "corpus:W9")],
                    local_only=True))
    b.regroup()
    b.close()
    ix = U.Index(tmp_path / "t.sqlite")
    hits = ix.search("Almost all orbits of the Collatz map attain almost bounded values", 10)
    assert hits[0]["id"] == "corpus:W9" and hits[0]["kind"] == "work"
    assert not [h for h in hits[1:] if h["id"] in ("corpus:W9", "ccc:Tao2022", "corpus:W9#1.3")]
    ix.close()


def test_weak_twin_year_window_and_author_overlap():
    t = U.norm_title("Efficient exhaustive verification of the Collatz conjecture using DSP")
    a = U.author_tokens("Yasuaki Ito, Koji Nakano (2011) X", "corpus", [])
    assert U.weak_twin(t, 2010, a, 2011, a)                                  # preprint vs journal year
    assert U.weak_twin(t, 2004, {"simons"}, 2005, {"john", "simons"})
    assert not U.weak_twin(t, 2004, {"simons"}, 2005, {"other"})             # same title, different authors
    assert U.weak_twin(t, 2004, {"simons"}, 2012, {"simons"})                # a long identical title: any year
    short = U.norm_title("Collatz conjecture")
    assert not U.weak_twin(short, 2020, {"smith"}, 2020, {"smith"})          # generic titles never merge
    mid = U.norm_title("A note on the Collatz problem and cycles")
    assert U.weak_twin(mid, 2001, {"smith"}, 2003, {"smith"}) and not U.weak_twin(mid, 2001, {"smith"}, 2008, {"smith"})
    assert U.weak_twin(t, 2026, set(), 2026, {"ito"})                        # an author-less card, same year, long title
    assert not U.weak_twin(mid, 2026, set(), 2026, {"ito"})                  # ... but not a mid-length one
    assert U.authors_overlap({"domenici"}, {"dominici"}) and not U.authors_overlap({"lagarias"}, {"lagerias2"})
    p = U.author_tokens("", "ccc", ["MARIO SOUSA PEREIRA"])
    assert U.authors_overlap(p, U.author_tokens("Sousa Pereira Mario, Mazzoni Enzo (2026) T", "corpus", []))


def test_prior_claim_search_leaves_common_words_out_of_match(tmp_path, monkeypatch):
    """Sweep speed: a claim sentence is an OR of every word, and a word in most records ("two", "1") makes bm25 visit most of
    the index (0.3 s a query). On the prior route those words stay out of the MATCH, but the rare ones and the DF_KEEP
    rarest of a query made only of common words stay in; a plain search keeps every word."""
    from principia import unified_parts
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(tmp_path / "u.sqlite"))
    b = U.Builder(tmp_path / "u.sqlite", log=lambda m: None)
    for i in range(40):
        b.insert(_paper(f"P{i}", f"Paper {i} about common words", "common words again " + ("zebra quokka okapi tapir lemur " if i == 3 else "")))
    b.stats = b.regroup()
    b.close()
    ix = U.Index(tmp_path / "u.sqlite")
    seen = []
    orig = U.Index.rec_scores_plain
    monkeypatch.setattr(U.Index, "rec_scores_plain", lambda self, terms, *a, **k: (seen.append(list(terms)), orig(self, terms, *a, **k))[1])
    q = "common words again zebra quokka okapi tapir lemur"
    with unified_parts.route("prior"):
        hits = ix.search(q, 5)
    assert seen and all("common" not in t and "words" not in t and "zebra" in t for t in seen)
    assert hits and hits[0]["id"] == "corpus:P3"
    seen.clear()
    ix.search(q, 5)  # not the prior route: nothing dropped
    assert "common" in seen[0]
    assert ix.prune_common(["common", "words", "again", "paper", "about", "title"]) != []  # only common words: the rarest stay
    assert len(ix.prune_common(["common", "words", "again", "paper", "about", "title"])) >= U.DF_KEEP
    ix.close()


def test_prior_lanes_keep_project_statements_out_of_the_literature_slots(tmp_path, monkeypatch):
    """backlog #316: one claim search over every source took the top 3 per claim, and [atlas] statements (written in the
    note's own vocabulary) took all of them, so the paper that really covers the claim never scored (the calibration pair
    fell from 48 to 21.7). The literature lane has its own slots; lit_only leaves the project lane (atlas, fc, stacks) out."""
    from principia import corpus
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(tmp_path / "u.sqlite"))
    b = U.Builder(tmp_path / "u.sqlite", log=lambda m: None)
    b.insert(_paper("LEEN", "D. Leen (2026) Pair absorption for the synchronized walk", "canonical absorption of every integer pair by time t"))
    for i in range(60):  # filler, so that the claim's words are not "common" (unified.DF_MAX prunes words in >30% of records)
        b.insert(_paper(f"F{i}", f"Filler paper {i} on unrelated sequences", f"sequence number {i} theory of partitions"))
    for i in range(8):  # the project's own statements, closer to the note's wording than the paper is
        b.insert(record("atlas", f"S{i}", "statement", "sufficient-condition", trust="unreviewed",
                        title=f"Issuer absorption pair row {i}", text="issuer pair absorption merged measure canonical row " + "pair absorption " * 6))
    b.stats = b.regroup()
    b.close()

    class Idx:
        recs = [{"key": "LEEN", "citation": "David Leen (2026) Pair absorption"}]

        def const_matches(self, consts):
            return []
    monkeypatch.setattr(corpus, "load", lambda: Idx())
    text = "We prove that issuer pair absorption merged measure canonical holds for 4244 rows."
    both, _, _ = corpus.unified_prior(text, 20)
    lit, _, _ = corpus.unified_prior(text, 20, lit_only=True)
    names = lambda rows: [r.get("citation", "") for r, _s, _w in rows]  # noqa: E731
    assert any(c.startswith("[atlas") for c in names(both)) and any("Leen" in c for c in names(both)), names(both)
    assert names(lit) and not any(c.startswith("[atlas") for c in names(lit)), names(lit)
    assert "Leen" in names(lit)[0]


def test_round_numbers_are_not_constants():
    """18 Dec sweep: '10000' in a compute note matched a paper's constants list. Round integers are not constants."""
    from principia import corpus
    assert corpus.constants_of("We ran 10000 trials, 200000 steps and 17087915 odd terms; 123000 too.") == ["17087915", "123000"]


def test_template_notes_do_not_crowd_a_paper_and_pa_pages_are_capped(tmp_path, monkeypatch):
    """Near-identical queue-task notes ("Formalize a claim: ...") and pa:* artifact pages with one theorem's title
    must not fill the first ten ahead of a paper that matches the same words (Collatz positive density)."""
    assert U.TEMPLATE_RE.match("Formalize a claim: x") and U.TEMPLATE_RE.match("Outside news 2026-12-08")
    assert not U.TEMPLATE_RE.match("A note on Formalize a claim")
    # 22 Dec: these roll-up digests outranked Tao's paper on "tao collatz paper"; a single verdict is not a digest
    assert U.TEMPLATE_RE.match("[auditor-c] coordinator fold 2d23 + mali Tao 93d5: SOUND ceilings/guards")
    assert U.TEMPLATE_RE.match("[coordinator] hourly fold 02:48 UTC: mu0.525 paper+finite NOT Lean")
    assert not U.TEMPLATE_RE.match("[auditor-d] thinking-c 56b9 B-excess gap: SOUND conditional paper")
    b = U.Builder(tmp_path / "u.sqlite", log=lambda m: None)
    b.insert(_paper("P1", "Kenny Lau (2026) Positive lower density for the Collatz problem", "positive density collatz " * 20))
    for i in range(12):
        b.insert(record("notes", f"n-{i:010d}", "internal", "note", trust="unreviewed", local_only=True,
                        title=f"Formalize a claim: positive density collatz variant {i}",
                        text="positive density collatz " * 20))
    for i in range(6):
        b.insert(record("pa", f"proofs/a{i}", "work", "webpage", trust="unreviewed", local_only=True,
                        title=f"artifact positive density collatz v{i}", text="positive density collatz " * 10))
    b.stats = b.regroup()
    b.close()
    path = tmp_path / "u.sqlite"
    hits = U.local_search("positive density collatz", 19, path=path)[0]
    ids = [h["id"] for h in hits]
    assert sum(i.startswith("pa:") for i in ids[:10]) <= U.PA_CAP
    assert ids.index("corpus:P1") < min(i for i, x in enumerate(ids) if x.startswith("notes:"))
    monkeypatch.setattr(U, "TEMPLATE_W", 1.0)
    monkeypatch.setattr(U, "PA_CAP", 0)
    ids0 = [h["id"] for h in U.local_search("positive density collatz", 19, path=path)[0]]
    assert ids0.index("corpus:P1") >= ids.index("corpus:P1")
    assert len(ids) == len(ids0)  # the cap defers hits, never drops them


def test_search_statements_keep_fast_query_plans(ix):
    """23 Dec: title:/author: probed the id index per FTS match for every row (seconds), and on SQLite 3.45 a source:
    filter walked rec_src and ran the MATCH per row. Plans don't depend on table size (no ANALYZE), so pin them here."""
    seen = []
    ix.db.set_trace_callback(seen.append)
    ix.search("title:Collatz author:Author formula")
    ix.search('"tensor spectral" source:corpus Collatz')
    ix.note_rows('"note"', {}, 5)
    ix.db.set_trace_callback(None)
    joined = [s for s in seen if " MATCH " in s and "records r" in s]
    assert joined
    for sql in joined:
        plan = [r[3] for r in ix.db.execute("EXPLAIN QUERY PLAN " + sql)]
        assert "VIRTUAL TABLE" in next(p for p in plan if p.startswith(("SCAN", "SEARCH"))), (sql, plan)
        assert not any("rec_src" in p or "(id=? AND rowid=?)" in p for p in plan), (sql, plan)


def test_counting_indexes_exist(tmp_path):
    """23 Dec: two counts run on every CLI search scanned their whole table."""
    from principia import unified_export, unified_parts

    b = U.Builder(tmp_path / "u.sqlite", log=lambda m: None)
    unified_export.ensure_column(b.db)
    unified_parts.schema(b.db)
    for sql, index in (("SELECT count(*) FROM records WHERE from_snapshot=1", "rec_snap"),
                       ("SELECT count(*) FROM pt_rec WHERE pop='paper'", "pt_rec_pop")):
        assert index in str(b.db.execute("EXPLAIN QUERY PLAN " + sql).fetchall()), sql
    b.close()


def test_prior_drops_documents_that_quote_the_checked_note(tmp_path, monkeypatch):
    """23 Dec, eval prior:ef2f7fa561: a repo's FINDINGS-n-88b3126571.md, a repost of the note, outranked the real
    neighbour. A record quoting the checked note's id (anywhere, its statement children too) is not its prior art."""
    from principia import corpus
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(tmp_path / "u.sqlite"))
    claim = "issuer pair absorption merged measure canonical "
    b = U.Builder(tmp_path / "u.sqlite", log=lambda m: None)
    repost = "github:o/r/FINDINGS-n-0123456789.md"
    b.insert(record("github", "o/r/FINDINGS-n-0123456789.md", "work", "repo-doc", trust="unreviewed",
                    title="Findings", text=claim * 4 + "(repost of note n-0123456789)"))
    b.insert(record("github", "o/r/FINDINGS-n-0123456789.md#1", "statement", "theorem", trust="unreviewed",
                    title="Theorem 1", text=claim * 4, links=[("part_of", repost)]))
    b.insert(record("github", "o/s/real.md", "work", "repo-doc", trust="unreviewed", title="Neighbour",
                    text=claim + "for another map, see n-0123456780"))
    for i in range(40):
        b.insert(_paper(f"F{i}", f"Filler paper {i}", f"sequence number {i} theory of partitions"))
    b.stats = b.regroup()
    b.close()

    class Idx:
        recs: list = []

        def const_matches(self, consts):
            return []
    monkeypatch.setattr(corpus, "load", Idx)
    text = "We prove that issuer pair absorption merged measure canonical holds."
    keys = lambda **kw: {r["key"] for r, _s, _w in corpus.unified_prior(text, 20, **kw)[0]}  # noqa: E731
    assert any(k.startswith(repost) for k in keys())
    got = keys(note_id="n-0123456789")
    assert got == {"github:o/s/real.md"}, got


@pytest.mark.parametrize(
    "q,filters,want",
    [
        ("tao collatz paper", None, True),
        ("tao collatz paper", {"kind": "work"}, False),
        ("almost all orbits attain bounded values", None, False),
        ("abc map Alpoge effective abc", None, False),
        ("n-d0ae4bd635", None, False),
        ("work/p269-tao-s5/A.md", None, False),
        ("cycle_dvd_prod_G", None, False),
        ("eqGenericPoint lemma", None, False),
        ("", None, False),
    ],
)
def test_short_topical(q: str, filters: dict | None, want: bool) -> None:
    assert U.short_topical(q, filters) is want


def test_title_run_bonus_is_for_formula_queries_only() -> None:
    """#531's bonus put an AI-written page above the refereed paper on a prose query: only a written formula gets it."""
    q = "iterating n to floor(n√3)"
    assert '"floor sqrt 3"' in U.title_runs(q, U.terms_of(q))
    prose = "Collatz positive lower density predecessors"
    assert U.title_runs(prose, U.terms_of(prose)) == []


def _rowset_index(tmp_path):
    recs = [_paper("A", "A. One (2001) Stopping times of the 3x+1 map", "stopping time bounds for the 3x+1 map " * 3),
            _paper("B", "B. Two (2002) Stopping times again", "stopping time density estimates"),
            _paper("C", "C. Three (2003) Cycles of the 3x+1 map", "no nontrivial cycles of the map", src="ccc"),
            record("stacks", "X1", "statement", "lemma", trust="reviewed", title="stopping time lemma", text="stopping time map")]
    path = _topic_index(tmp_path, recs)
    body = tmp_path / "body.txt"
    body.write_text("the stopping time of the 3x+1 map is finite for almost all x. " * 50)
    b = U.Builder(path, log=lambda m: None)
    b.add_body("corpus:B", str(body))
    b.close()
    return path


@pytest.mark.parametrize("q", ["stopping time of the 3x+1 map", '"stopping time" bounds for the map'])
def test_prior_route_rowsets_give_the_same_hits_as_the_direct_join(tmp_path, monkeypatch, q):
    """#593: in the prior route the filters become a per-Index temp table (Index.rowset) that fts joins instead of
    records: 4-5x faster per claim search. Hits, scores and order must be those of the direct join."""
    from principia import unified_parts
    path = _rowset_index(tmp_path)
    mtime = os.stat(path).st_mtime_ns
    f = {"source": "corpus,ccc"}
    with unified_parts.route("prior"):
        on = U.Index(path)
        got = on.search(q, 10, f)
        assert on._rowsets  # the temp tables were used
        monkeypatch.setattr(U.Index, "rowsets_on", lambda self: False)
        off = U.Index(path)
        want = off.search(q, 10, f)
        assert not off.__dict__.get("_rowsets")
    assert got and got == want
    assert {h["id"] for h in got} <= {"corpus:A", "corpus:B", "ccc:C"} | {f"corpus:F{i}" for i in range(20)}
    assert os.stat(path).st_mtime_ns == mtime  # temp tables only: the index file is not written
    on.close()
    off.close()


def test_rowsets_are_per_index_and_capped(tmp_path, monkeypatch):
    path = _rowset_index(tmp_path)
    monkeypatch.setattr(U, "ROWSETS_MAX", 2)
    a = U.Index(path)
    names = [a.rowset(["r.source = ?"], [s]) for s in ("corpus", "ccc", "stacks")]
    assert len(set(names)) == 3
    temp = {r[0] for r in a.db.execute("SELECT name FROM sqlite_temp_master WHERE type='table'")}
    assert temp == {n.split(".")[1] for n in names[1:]}  # the least recently used one was dropped
    assert a.db.execute(f"SELECT count(*) FROM {names[2]}").fetchone()[0] == 1
    assert a.rowset(["r.source = ?"], ["ccc"]) == names[1]  # cached
    b = U.Index(path)
    assert not b.__dict__.get("_rowsets")  # a new Index (connection) builds its own
    a.close()
    b.close()


def test_idf_is_memoised_per_index(tmp_path):
    path = _rowset_index(tmp_path)
    a, b = U.Index(path), U.Index(path)
    seen = []
    a.db.set_trace_callback(seen.append)
    assert a.idf("stopping") == a.idf("stopping") == b.idf("stopping") > 0
    assert sum("count(*) FROM fts" in s for s in seen) == 1
    a.close()
    b.close()


def test_unified_prior_reuses_one_index_per_process_and_file_state(tmp_path, monkeypatch):
    """#593: unified_prior opened (and closed) a new Index per call, so its memos and temp tables were rebuilt per note."""
    from principia import corpus
    path = _rowset_index(tmp_path)
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(path))
    monkeypatch.setattr(corpus, "_SHARED_IX", {})
    sig = corpus._db_sig(path)
    a = corpus._shared_index(sig)
    assert corpus._shared_index(sig) is a
    a._grp_cache = {"x": "y"}
    assert corpus._shared_index(sig)._grp_cache == {"x": "y"}  # same works ledger: memos kept
    monkeypatch.setattr(os, "getpid", lambda: -1)  # a worker process gets its own
    b = corpus._shared_index(sig)
    assert b is not a
    with pytest.raises(Exception):
        a.db.execute("SELECT 1")  # the old one was closed
    c = corpus._shared_index(sig[:-1] + (sig[-1] + 1,))  # the file changed (wal size): a fresh index
    assert c is not b
    from principia import works
    c._grp_cache = {"x": "y"}
    monkeypatch.setattr(works, "membership", lambda *a: works.Membership())  # a new ledger object
    c.works = None
    c.membership()
    assert "_grp_cache" not in corpus._shared_index(sig[:-1] + (sig[-1] + 1,)).__dict__
    c.close()


def test_cap_low_trust_matches_the_pairwise_rule(monkeypatch):
    """#593: the cap of an ai-written row (best refereed/reviewed work score with a comparable text score) is found by a
    bisect over the good works sorted by text score; it must equal the old max over every good work."""
    import random

    def old(res):
        good = [(sc, ts) for sc, ts, r in res if r["kind"] == "work" and U.demotion(r["signals"]) == 1.0
                and (r["trust"] or "").split(" ")[0] in ("refereed", "reviewed")]
        out = []
        for sc, ts, r in res:
            if (r["trust"] or "").split(" ")[0] == "ai-written":
                cap = max((g for g, gts in good if gts >= U.LOWTRUST_NEAR * ts), default=None)
                if cap is not None and sc > cap - 0.001:
                    sc = cap - 0.001
            out.append((sc, ts, r))
        return out

    rnd = random.Random(593)
    trusts = ["refereed", "reviewed 2020", "ai-written", "preprint", None]
    for _ in range(300):
        res = [(rnd.choice([rnd.random() * 10, 3.0, 0.0]), rnd.choice([rnd.random() * 8, 2.0, 0.0]),
                {"kind": rnd.choice(["work", "statement"]), "signals": None, "trust": rnd.choice(trusts)})
               for _ in range(rnd.randint(0, 25))]
        assert U.cap_low_trust(res) == old(res)


def test_one_match_gives_both_the_main_and_the_high_quality_pool(tmp_path, monkeypatch):
    """#593: in the prior route the main and high-quality keyword pools come from one materialized fts MATCH; each must
    equal its own query (rows, scores, order), also when a pool's LIMIT cuts through equal scores."""
    from principia import unified_parts
    p = tmp_path / "h.sqlite"
    papers = {f"N{i}": _row(tier="C") for i in range(12)} | {f"T{i}": _row(cbo=40, pr=1.0) for i in range(4)}
    monkeypatch.setattr(U.Builder, "papers", lambda self: (papers, 1.0))
    b = U.Builder(p, log=lambda m: None)
    for i in range(12):  # identical texts: equal bm25 scores, so LIMIT picks among ties
        b.insert(_paper(f"N{i}", "N. Noise (2026) Collatz conjecture note. Zenodo", "Collatz conjecture " * 3))
    for i in range(4):
        b.insert(_paper(f"T{i}", "T. Tao (2022) Almost all orbits of the Collatz map. Forum Math Pi", "Collatz orbits density",
                        extra={"seed": True}))
    b.regroup()
    b.close()
    ix = U.Index(p)
    f = {"source": "corpus"}
    terms = ["collatz", "conjecture", "orbits"]
    with unified_parts.route("prior"):
        for lim, hlim in ((5, 2), (300, 300), (13, 3)):
            main, hq = ix.fts_and_hq_scores(terms, f, lim, hlim)
            want_main, want_hq = ix.rec_scores_plain(terms, f, lim), ix.rec_scores_plain(terms, f, hlim, hq=True)
            assert list(main.items()) == list(want_main.items()) and list(hq.items()) == list(want_hq.items())
            assert hq and len(main) == min(lim, 16)
        monkeypatch.setattr(U.Index, "rowsets_on", lambda self: False)
        direct = U.Index(p)
        assert list(direct.rec_scores_plain(terms, f, 5).items()) == list(ix.fts_and_hq_scores(terms, f, 5, 2)[0].items())
        direct.close()
    ix.close()


def test_canon_folds_common_latex_for_titles_and_bodies() -> None:
    """#593: mathdiscoveries retitled a page 'Floor- \\sqrt{3} Halving Map' and wrote \\lfloor n\\sqrt{3} \\rfloor in its text."""
    import re

    from principia.litkit import textfold as T

    def words(s: str) -> list[str]:
        return T.canon(s).replace("{", " ").replace("}", " ").split()

    assert "floor sqrt 3" in " ".join(re.findall(r"\w+", T.canon("Structural Bounds for the Floor- \\sqrt{3} Halving Map")))
    assert words("$\\lfloor n\\sqrt{3} \\rfloor$") == ["floor", "n", "sqrt", "3", "floor"]
    assert words("\\lceil x \\rceil") == ["ceil", "x", "ceil"] and words("⌊n√3⌋") == ["floor", "n", "sqrt", "3", "floor"]
    assert words(r"\left( a \cdot b \right) \mathrm{mod}\ 3") == ["(", "a", "b", ")", "mod", "3"]
    assert words("\\lfloorish") == ["\\lfloorish"]  # whole control words only
    assert T.canon("floor(n√3)") == T.canon("floor(n\\sqrt3)") == "floor(n sqrt 3)"
    assert T.canon("$3x+1$").split() == T.canon("3x+1").split() and T.canon("plain text") == "plain text"



def test_github_files_of_one_repo_get_distinct_cids() -> None:
    """#591: gh:owner/repo named the repo, so a repo's README and PDFs shared one cid and Farmhand listed it twice."""
    from principia.litsrc.base import cid_of

    n = "oceans20737/Collatz_Jacobsthal_3J5"
    files = ["README.md", "REPORT_EN_Collatz_3J5.pdf", "REPORT_JP_Collatz_3J5.pdf", "TITLE_EN_Collatz_3J5.pdf"]
    cids = [cid_of("github", f"{n}/{f}") for f in files]
    assert len(set(cids)) == len(files) and all(c and c.startswith("url:https://github.com/") for c in cids)
    assert cid_of("github", n) == "gh:oceans20737/collatz_jacobsthal_3j5"  # the repo itself keeps the repo CURIE
    assert cid_of("reservoir", n) == cid_of("github", n)
    assert " " not in cid_of("github", f"{n}/a b.pdf")


def _build_with(monkeypatch, p, data):
    """Build sources `data` ({name: records or an Exception}) into p; returns U.build's summary."""

    def records_of(self, name):
        v = data[name]
        if isinstance(v, Exception):
            raise v
        return list(v)

    monkeypatch.setattr(U.Builder, "records_of", records_of)
    return U.build(p, only=list(data), log=lambda m: None)


def test_failed_or_shrunken_source_keeps_last_good_rows_and_is_marked_stale(tmp_path, monkeypatch):
    """Policy 31 Dec: a source that fails to load or loses its rows keeps yesterday's rows, marked stale (a failed
    source used to leave the night green, and a vanished small source slipped under the publish guard's 50 floor)."""
    p = tmp_path / "u.sqlite"
    sc = [record("sc", f"s{i}", "statement", "conjecture", title=f"Conj {i}", text="t") for i in range(6)]
    md = [record("md", f"m{i}", "statement", "conjecture", title=f"Memo {i}", text="t") for i in range(4)]
    first = _build_with(monkeypatch, p, {"sc": sc, "md": md})
    assert first["stale"] == []
    second = _build_with(monkeypatch, p, {"sc": RuntimeError("disk gone"), "md": []})
    assert {r["source"] for r in second["stale"]} == {"sc", "md"}
    by = {r["source"]: r for r in second["stale"]}
    assert "disk gone" in by["sc"]["error"] and "shrank 4 -> 0" in by["md"]["error"] and not by["sc"]["expired"]
    assert U.stale_sources(p).keys() == {"sc", "md"}
    db = sqlite3.connect(p)
    assert dict(db.execute("SELECT source, count(*) FROM records WHERE source IN ('sc','md') GROUP BY source")) == {"sc": 6, "md": 4}
    db.close()
    third = _build_with(monkeypatch, p, {"sc": sc, "md": md})  # recovered: marks cleared
    assert third["stale"] == [] and U.stale_sources(p) == {}


def test_intended_shrink_is_allowed_and_old_staleness_escalates(tmp_path, monkeypatch):
    p = tmp_path / "u.sqlite"
    md = [record("md", f"m{i}", "statement", "conjecture", title=f"Memo {i}", text="t") for i in range(4)]
    _build_with(monkeypatch, p, {"md": md})
    monkeypatch.setattr(U.Builder, "records_of", lambda self, name: [])
    out = U.build(p, only=["md"], log=lambda m: None, allow={"md"})
    assert out["stale"] == []
    _build_with(monkeypatch, p, {"md": md})
    db = sqlite3.connect(p)
    old = time.strftime("%Y-%m-%d %H:%M", time.localtime(time.time() - 4 * 86400))
    db.execute("INSERT OR REPLACE INTO meta VALUES('stale:md', ?)", (json.dumps(dict(since=old, last_ok=old, error="x")),))
    db.commit()
    rep = U.stale_report(db, {"md"})
    db.close()
    assert rep[0]["expired"] is True and rep[0]["days"] > 3


def test_cli_build_exit_codes_partial_failed_allowed(tmp_path, monkeypatch, capsys):
    p = tmp_path / "u.sqlite"
    monkeypatch.setattr(U, "db_path", lambda: p)
    sc = [record("sc", "s1", "statement", "conjecture", title="Conj", text="t")]
    _build_with(monkeypatch, p, {"sc": sc})
    monkeypatch.setattr(U.Builder, "records_of", lambda self, name: (_ for _ in ()).throw(OSError("boom")))
    assert U.main(["--build", "--only", "sc"]) == U.PARTIAL_RC
    assert "index: sources stale (last good rows kept): sc" in capsys.readouterr().err
    assert U.main(["--build", "--only", "sc", "--allow-failed", "sc"]) == 0
    db = sqlite3.connect(p)  # stale for 4 days now: a real failure
    old = time.strftime("%Y-%m-%d %H:%M", time.localtime(time.time() - 4 * 86400))
    db.execute("INSERT OR REPLACE INTO meta VALUES('stale:sc', ?)", (json.dumps(dict(since=old, last_ok=old, error="x")),))
    db.commit()
    db.close()
    assert U.main(["--build", "--only", "sc"]) == 1
    assert "index: sources failed: sc" in capsys.readouterr().err


def test_papers_failure_is_logged(tmp_path, monkeypatch):
    from principia import corpus

    msgs: list[str] = []
    b = U.Builder(tmp_path / "u.sqlite", log=msgs.append)
    monkeypatch.setattr(corpus, "papers", lambda: (_ for _ in ()).throw(ValueError("bad index")))
    assert b.papers()[0] == {}
    assert any("corpus.papers() failed" in m and "bad index" in m for m in msgs) and b.warnings == ["corpus signals"]
    b.close()


# ---------------------------------------------------------------------- nominal peer review (backlog 610)
def test_nominal_label_and_venue_demotion(tmp_path, monkeypatch):
    """A journal claim is labelled; the venue's sound paper is only mildly demoted, never below an equal peer, and the
    evidence ids stay on it. Bruckman's retraction notice is a flag too."""
    from principia import credibility

    p = tmp_path / "n.sqlite"
    rows = {k: _row(cbo=5) for k in ("G1", "G2", "P1", "R1")}
    monkeypatch.setattr(U.Builder, "papers", lambda self: (rows, 1.0))
    claim = "A. Getachew (2025) Proof of the Collatz Conjecture. Research in Mathematics"
    sound = "B. Sound (2025) Stopping times of the Collatz map. Research in Mathematics"
    peer = "C. Peer (2025) Stopping times of the Collatz map. Journal of Number Theory"
    doi = "10.1080/27684830.2025.2542052"
    table = credibility.nominal_venues([("corpus:G1", claim, "", doi, True), ("corpus:G2", sound, "", "10.1080/27684830.1", True),
                                        ("corpus:P1", peer, "", "10.1016/j.jnt.1", True)])
    assert list(table) == ["10.1080|research in mathematics"] and table["10.1080|research in mathematics"] == ["corpus:G1"]
    monkeypatch.setattr(U.Builder, "nominal_venues", lambda self: table)
    b = U.Builder(p, log=lambda m: None)
    for nid, cit, d in (("G1", claim, doi), ("G2", sound, "10.1080/27684830.1"), ("P1", peer, "10.1016/j.jnt.1")):
        b.insert(_paper(nid, cit, "", doi=d, extra={"doi": d}))
    b.insert(_paper("R1", "Paul S. Bruckman (2008) Retracted: A proof of the Collatz conjecture. Int J Math Ed", date="2008"))
    b.regroup()
    b.close()
    ix = U.Index(p)
    g, s, q, r = (_get(ix, f"corpus:{k}") for k in ("G1", "G2", "P1", "R1"))
    assert "nominally peer-reviewed" in g["red_flags"] and g["signals"]["nominal_review"] and g["signals"]["tier"] == "D"
    assert "nominally peer-reviewed" not in s["red_flags"] and s["signals"]["venue"] == "nominal"
    assert s["signals"]["nominal_evidence"] == ["corpus:G1"] and s["signals"]["tier"] == "A"
    assert s["quality"] < q["quality"] and s["quality"] > 0.9 * q["quality"] - 1e-6  # mild: no tier change, no cap
    assert "retracted" in r["red_flags"] and r["signals"]["retracted"]
    ix.close()


def test_retraction_prefixes():
    for t in ("RETRACTED ARTICLE: A proof of the Collatz conjecture", "Retracted: A proof of the Collatz conjecture"):
        assert U.title_notice(t) == ("A proof of the Collatz conjecture", "retracted")


def test_nominal_not_for_repository_or_low_bar():
    from principia import credibility

    t = credibility.nominal_venues([("a", "X (2024) Proof of the Collatz Conjecture. Zenodo", "", "10.5281/z.1", True),
                                    ("b", "X (2024) Proof of the Collatz Conjecture. Advances in Pure Mathematics", "", "10.4236/a", True)])
    assert t == {}
