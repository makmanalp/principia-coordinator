"""Search operators (#299): "phrase", -word, title:, author:, year:, source:; accents and hyphens (#277)."""
import pytest

from principia import qparse, unified as U
from principia.litsrc.base import record


def _r(src, nid, title, text="", authors=None, date="1995", kind="work", sub="paper", **kw):
    return record(src, nid, kind, sub, trust="refereed", title=title, text=text, authors=authors or [], date=date, **kw)


@pytest.fixture
def ix(tmp_path, monkeypatch):
    p = tmp_path / "u.sqlite"
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(p))
    b = U.Builder(p, log=lambda m: None)
    for r in [
        _r("corpus", "A", "Stopping times for the Collatz map", "We bound the stopping time of orbits.", ["Jane Roe"], "2001"),
        _r("corpus", "B", "Orbits and time of stopping", "stopping and time appear apart here. Collatz.", ["John Doe"], "2010"),
        _r("corpus", "C", "Collatz in Lean", "A Collatz formalisation.", ["Jane Roe"], "2020"),
        _r("corpus", "D", "Notes on the 2-adic Collatz extension", "the 2-adic extension", ["Ann Lee"], "2015"),
        _r("stacks", "0AAA", "proetale-theorem-pe", "Pro-\\'etale base change holds. Collatz-free text.", kind="statement", sub="theorem"),
        _r("stacks", "0AAB", "proetale-lemma-x", "The proetale site of a scheme.", kind="statement", sub="lemma"),
        _r("stacks", "0AAC", "etale-lemma", "Etale cohomology and pro-objects.", kind="statement", sub="lemma"),
    ]:
        b.insert(r)
    long = tmp_path / "body.txt"
    long.write_text("lorem ipsum " * 50 + " the zebra criterion holds " + "dolor " * 50)
    b.add_body("corpus:C", str(long))
    b.stats = b.regroup()
    b.close()
    i = U.Index(p)
    yield i
    i.close()


def ids(hits):
    return [h["id"] for h in hits]


def test_parse_leaves_plain_queries_alone():
    for q in ["collatz stopping time", "p-adic 3x-1 -5", "2-adic", "Theorem: foo", "foo:bar baz", "x^0,84", "-adic"]:
        o = qparse.parse(q)
        assert not o.phrases and not o.filters, q
    for q in ["collatz stopping time", "p-adic 3x-1", "x^0.84"]:
        assert qparse.split(q, {"kind": "work"}) == (q, {"kind": "work"})


def test_parse_operators():
    o = qparse.parse('collatz "stopping time" -lean title:orbits author:"Jane Roe" year:2000-2010 source:corpus')
    assert o.plain == "collatz" and o.phrases == ["stopping time"] and o.exclude == ["lean"]
    assert o.title == ["orbits"] and o.author == ["Jane Roe"]
    assert o.filters == {"years": (2000, 2010), "source": "corpus"}
    assert qparse.parse("year:2020").filters["years"] == (2020, 2020)
    assert qparse.parse("year:..1990").filters["years"] == (None, 1990)
    assert qparse.parse('say "unbalanced quote').phrases == []
    assert qparse.parse("collatz -adic").exclude == ["adic"]
    assert qparse.parse("“stopping time”").phrases == ["stopping time"]


def test_phrase_is_required(ix):
    plain = ids(ix.search("stopping time", 10))
    assert "corpus:B" in plain  # words apart still match as an OR of terms
    assert ids(ix.search('"stopping time"', 10)) == ["corpus:A"]
    assert ids(ix.search('collatz "stopping time"', 10)) == ["corpus:A"]


def test_body_phrase_is_required(ix):
    assert ids(ix.search('"zebra criterion"', 10)) == ["corpus:C"]
    assert ids(ix.search('"criterion zebra"', 10)) == []


def test_exclusion(ix):
    assert "corpus:C" in ids(ix.search("collatz", 10))
    r = ids(ix.search("collatz -lean", 10))
    assert "corpus:C" not in r and "corpus:A" in r
    assert "corpus:A" not in ids(ix.search('collatz -"stopping time"', 10))


def test_field_operators(ix):
    assert ids(ix.search("collatz title:lean", 10)) == ["corpus:C"]
    assert set(ids(ix.search("collatz author:roe", 10))) == {"corpus:A", "corpus:C"}
    assert ids(ix.search("collatz year:2005..2012", 10)) == ["corpus:B"]
    assert set(ids(ix.search("etale source:stacks", 10))) <= {"stacks:0AAA", "stacks:0AAB", "stacks:0AAC"}


def test_hyphen_and_accent_variants_find_the_same_records(ix):
    """#277: pro-étale / pro-etale / proetale all reach the stacks records, and the 2-adic token survives."""
    want = {"stacks:0AAA", "stacks:0AAB"}
    for q in ["pro-étale", "pro-etale", "Pro–Étale", "proetale"]:
        got = set(ids(ix.search(q, 5, {"source": "stacks"})))
        assert want <= got, (q, got)
    assert "corpus:D" in ids(ix.search("2-adic", 5))
    assert U.terms_of("pro-etale") == ["pro", "etale"]  # the phrase bonus keeps the plain terms
    assert U.terms_of("pro-etale", joined=True) == ["pro", "etale", "proetale"]


def test_counts_honour_operators(ix):
    assert ix.count('"stopping time"') == 1
