"""principia/numtok.py (numeric tokens) and principia/unified_parts.py (partitioned index, PRINCIPIA_INDEX=v2)."""
import pytest

from principia import numtok, unified as U, unified_parts as P
from principia.litsrc.base import record


@pytest.mark.parametrize("a,b", [
    ("exponent 0.84", "density x^0.84"),
    ("x^{0.84}", "21/25"),
    ("\\frac{21}{25}", "0.8400"),
    ("log_2 3", "log2(3)"),
    ("log 3 / log 2", "\\frac{\\log 3}{\\log 2}"),
    ("log_2 3", "the constant 1.58496"),
    ("c > log 3/log 4", "c > 0.79248"),
])
def test_same_constant_written_different_ways(a, b):
    assert set(numtok.tokens(a)) & set(numtok.tokens(b))


def test_precision_prefixes():
    assert "n0p94995" in numtok.tokens("0.9499555")
    assert set(numtok.tokens("0.9499555")) & set(numtok.tokens("exponent 0.94995"))
    assert not set(numtok.tokens("0.84")) & set(numtok.tokens("0.85"))


def test_ids_years_and_labels_are_not_constants():
    t = ("arXiv:0910.1944 doi:10.4236/abc.2020.1 Zbl 0567.10006 MR1234567 ISBN 978-3-16-148410-0 MSC 11B83 "
         "in 2023, Theorem 1.3, Lemma 4.12, 0.5, https://example.org/a/1.2345")
    assert numtok.tokens(t) == []
    assert set(numtok.tokens(t + " and 196609 and 0.84")) == {"n196609", "n0p84"}


def test_cap_per_record():
    text = " ".join(f"0.{i:04d}1" for i in range(500))
    assert len(numtok.numbers(text)) == numtok.CAP


@pytest.fixture
def v2(tmp_path, monkeypatch):
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(tmp_path / "u.sqlite"))
    monkeypatch.setenv("PRINCIPIA_INDEX", "v2")
    monkeypatch.setattr(P, "BLEND", 0.0)  # a 5-record index has no usable idf for the plain score: test the numeric field alone
    b = U.Builder(tmp_path / "u.sqlite", log=lambda m: None)
    mk = lambda i, title, text: record("corpus", i, "work", "paper", trust="refereed", title=title, text=text, date="1995")
    for r in [mk("A", "Smith (1990) Density estimate for stopping times", "We show the exceptional set has size at most x^{0.84}."),
              mk("B", "Jones (1991) Another density estimate", "The bound is 21/25 of the interval."),
              mk("C", "Brown (1992) Unrelated paper on density", "Constants 0.85 and 0.83 appear."),
              record("stacks", "0ABC", "statement", "lemma", trust="reviewed", title="density-lemma", text="density of a set",
                     local_only=True),
              record("notes", "n-0123456789", "internal", "note", trust="unreviewed", title="a note", text="density " * 4000,
                     local_only=True)]:
        b.insert(r)
    b.db.commit()
    b.close()
    return U.Index(tmp_path / "u.sqlite")


def test_v2_tables_and_numeric_match(v2):
    assert P.active(v2)
    ids = lambda q, **f: [h["id"] for h in v2.search(q, 5, f)]
    # the same constant written three ways finds both papers that hold it, not the near misses
    for q in ("0.84", "x^0.84 exceptional", "21/25"):
        assert set(ids(q, source="corpus")[:2]) == {"corpus:A", "corpus:B"}, q
    assert "corpus:C" not in ids("21/25", source="corpus")[:2]


def test_v2_delete_and_rebuild(v2, tmp_path, monkeypatch):
    b = U.Builder(tmp_path / "u.sqlite", log=lambda m: None)
    b.delete_where("id=?", ("corpus:A",))
    b.db.commit()
    assert b.parts
    n = b.db.execute("SELECT count(*) FROM pt_rec").fetchone()[0]
    assert n == 4
    b.close()


def test_flag_v1_ignores_parts(v2, monkeypatch):
    monkeypatch.setenv("PRINCIPIA_INDEX", "v1")
    v2._parts = None
    assert not P.active(v2)
    assert v2.search("density", 3, {"source": "corpus"})


def test_take_flag(monkeypatch):
    monkeypatch.setenv("PRINCIPIA_INDEX", "")
    assert P.take_flag(["corpus", "x", "--index", "v2", "--n", "3"]) == ["corpus", "x", "--n", "3"]
    import os
    assert os.environ["PRINCIPIA_INDEX"] == "v2"


def test_auto_routing_prior_uses_plain_scoring(v2, monkeypatch):
    """#297: with no flag the partitioned scoring is on for search, but off inside a `prior` claim search; the flag forces either."""
    monkeypatch.delenv("PRINCIPIA_INDEX")
    v2._parts = None
    assert P.active(v2) and P.forced() is None
    with P.route("prior"):
        assert not P.active(v2)
    assert P.active(v2)  # the route ends with its scope
    monkeypatch.setenv("PRINCIPIA_INDEX", "v2")
    with P.route("prior"):
        assert P.active(v2)  # forced v2 beats the route
    monkeypatch.setenv("PRINCIPIA_INDEX", "v1")
    assert not P.active(v2)


def test_unset_flag_does_not_build_parts(tmp_path, monkeypatch):
    """Building the partitioned tables stays opt-in (`./p lit index --parts`); only an index that has them keeps them."""
    monkeypatch.delenv("PRINCIPIA_INDEX", raising=False)
    b = U.Builder(tmp_path / "p.sqlite", log=lambda m: None)
    assert not b.parts
    b.close()


def test_title_copy_text_is_not_a_second_title_match():
    from principia import unified_parts

    # Korec 1994 has no abstract: its text is the title minus author/year, written without the $..$ of the title
    assert unified_parts.title_copy("Ivan Korec (1994) A density estimate for the $3x+1$ problem. Czech digital library",
                                    "A density estimate for the 3x + 1 problem")
    assert not unified_parts.title_copy("Ivan Korec (1994) A density estimate for the $3x+1$ problem.",
                                        "We prove a density estimate for the 3x+1 problem by a sieve.")
    assert not unified_parts.title_copy("Some title", "") and not unified_parts.title_copy("Some title", None)


def test_names_it_whole_word_and_folded():
    from principia import unified

    assert unified.names_it("Paul S. Bruckman (2008) RETRACTED ARTICLE: A proof", ("bruckman",))
    assert not unified.names_it("Paul S. Bruckmann (2008) A proof", ("bruckman",))
    assert not unified.names_it("A proof of the Collatz conjecture", ())
