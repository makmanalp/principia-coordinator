"""principia/bm25f.py: BM25F and variants in SQL (#302). A small index; the real-index numbers are in the sweep, not here."""
import pytest

from principia import bm25f, unified as U
from principia.litsrc.base import record


def _mk(i, title, text):
    return record("corpus", i, "work", "paper", trust="refereed", title=title, text=text, date="1995")


@pytest.fixture
def ix(tmp_path, monkeypatch):
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(tmp_path / "u.sqlite"))
    monkeypatch.setenv("PRINCIPIA_INDEX", "v1")
    monkeypatch.delenv("PRINCIPIA_BM25F", raising=False)
    b = U.Builder(tmp_path / "u.sqlite", log=lambda m: None)
    recs = [_mk("T", "Stopping time density", "A short note."),
            _mk("L", "Notes", "stopping time density " + "filler word " * 300),
            _mk("M", "A survey of the stopping time", "density of stopping times is studied in " + "other matters " * 20)]
    recs += [_mk(f"x{i}", f"Unrelated paper {i}", "orbit cycle trajectory " * (1 + i % 5)) for i in range(40)]
    for r in recs:
        b.insert(r)
    b.db.commit()
    bm25f.build(b.db)
    b.db.commit()
    b.close()
    return U.Index(tmp_path / "u.sqlite")


def _scores(ix, q, spec, **f):
    cfg = bm25f.config(spec)
    where, args = ix.filters_sql(f)
    terms = U.terms_of(q)
    s = bm25f.scores(ix.db, terms, where, args, 50, cfg)
    return {ix.db.execute("SELECT id FROM records WHERE rowid=?", (k,)).fetchone()[0]: v for k, v in s.items()}


def test_bm25_variant_is_fts5s_formula(ix):
    """variant=bm25 rebuilds FTS5's bm25(fts, weights) in SQL: the same numbers (so the others differ only by design)."""
    w = (U.W_TITLE, U.W_TEXT, U.W_STMT, U.W_TAGS)
    for q in ("stopping time density", "density", "orbit cycle"):
        ref = {r[0]: r[1] for r in ix.db.execute(
            "SELECT r.id, -bm25(fts,?,?,?,?) FROM fts JOIN records r ON r.rowid=fts.rowid WHERE fts MATCH ?",
            (*w, U.match_expr(U.terms_of(q))))}
        got = _scores(ix, q, "variant=bm25")
        assert set(got) == set(ref)
        for k in ref:
            assert got[k] == pytest.approx(ref[k], rel=1e-9), (q, k)


def test_bm25f_normalises_each_field_by_its_own_length(ix):
    """The long text of L must not sink its title match the way whole-row normalisation does; and the short note T leads."""
    whole = _scores(ix, "stopping time density", "variant=bm25")
    f = _scores(ix, "stopping time density", "variant=bm25f")
    assert f["corpus:T"] > f["corpus:L"] > 0
    assert f["corpus:L"] / f["corpus:T"] > whole["corpus:L"] / whole["corpus:T"]


@pytest.mark.parametrize("v", bm25f.VARIANTS)
def test_every_variant_scores_every_match_and_filters(ix, v):
    s = _scores(ix, "stopping density", f"variant={v}")
    assert {"corpus:T", "corpus:L", "corpus:M"} <= set(s) and all(x > 0 for x in s.values())
    assert set(_scores(ix, "stopping density", f"variant={v}", source="nowhere")) == set()


def test_plus_and_l_differ_from_plain_bm25f(ix):
    base = _scores(ix, "density", "variant=bm25f")
    assert _scores(ix, "density", "variant=bm25plus")["corpus:L"] > base["corpus:L"]
    assert _scores(ix, "density", "variant=bm25l")["corpus:L"] != base["corpus:L"]


def test_switch_is_off_by_default_and_ignored_without_tables(ix, monkeypatch):
    assert bm25f.config("") is None and bm25f.config("off") is None
    monkeypatch.setenv("PRINCIPIA_BM25F", "bm25f")
    assert ix.search("stopping time density", 3)
    ix.db.close()
    # an index without the tables falls back to FTS5's bm25 (the old behaviour) instead of failing
    import sqlite3
    d = sqlite3.connect(str(ix.path))
    d.execute("DELETE FROM meta WHERE k='bm25f'")
    d.commit()
    d.close()
    ix2 = U.Index(ix.path)
    assert not bm25f.available(ix2.db)
    assert ix2.search("stopping time density", 3)
    ix2.close()


def test_bad_variant_is_an_error():
    with pytest.raises(ValueError):
        bm25f.config("variant=bm26")


def test_varints():
    assert bm25f.varints(bytes([5, 0x81, 0x01, 0, 0x84, 0x5B])) == [5, 129, 0, 603]  # big-endian, as in FTS5's docsize


def test_pagerank_share_reweights_quality_at_query_time(monkeypatch):
    """PR_SHARE (tuning knob, default the build's 0.25) moves weight between tier and PageRank without a rebuild."""
    row = {"quality": 0.5 * 1.0 + 0.25 * 0.64 + 0.0, "signals": '{"tier": "A", "pagerank_norm": 0.64}'}
    q = lambda: U.Index.quality_of(None, row)
    assert q() == pytest.approx(row["quality"])
    monkeypatch.setattr(U, "PR_SHARE", 0.0)
    assert q() == pytest.approx(row["quality"] - 0.25 * (0.64 - 1.0))
    monkeypatch.setattr(U, "PR_SHARE", 0.5)
    assert q() == pytest.approx(row["quality"] + 0.25 * (0.64 - 1.0))
    assert U.Index.quality_of(None, {"quality": 0.4, "signals": None}) == 0.4  # records without a tier are untouched
