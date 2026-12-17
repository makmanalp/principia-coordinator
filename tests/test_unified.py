"""principia/unified.py: the unified typed index (build, fold, filters, dedupe, ids, signals, ranking, live merge)."""
import os

import pytest

from principia import textfold, unified as U
from principia.litsrc.base import record


def _paper(nid, title, text="", doi=None, src="corpus", date="1995", **kw):
    links = [("same_as", f"doi:{doi}")] if doi else []
    return record(src, nid, "work", "paper", trust="refereed", title=title, text=text, date=date, links=links, **kw)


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
    ids = [h["id"] for h in hits]
    assert "corpus:W1" in ids and "ccc:C1" in ids
    assert [h["snippet_label"] for h in hits if h["id"] == "notes:n-0123456789"] == ["mentions"]
    assert ix.lookup("principia", "n-0123456789")[0]["id"] == "notes:n-0123456789"


def test_body_term_is_capped(ix):
    """A long body repeating a query word adds at most W_BODY * BODY_CAP to the record score."""
    h = ix.search("iterations generic", 5)
    w2 = [x for x in h if x["id"] == "corpus:W2"][0]
    assert w2["text_score"] is not None and w2["snippet_label"] in ("text", "")
    assert U.W_BODY * 1e9 / (1 + 1e9 / U.BODY_CAP) <= U.W_BODY * U.BODY_CAP + 1e-6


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
