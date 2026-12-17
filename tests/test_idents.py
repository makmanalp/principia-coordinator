"""principia/idents.py: the identifier registry (real-world spellings)."""
import pytest

from principia import idents as I


@pytest.mark.parametrize("raw,want", [
    ("10.1090/S0025-5718-1995-1282821-6", "10.1090/s0025-5718-1995-1282821-6"),
    ("doi:10.1090/S0025-5718-1995-1282821-6.", "10.1090/s0025-5718-1995-1282821-6"),
    ("https://doi.org/10.2307/2322189", "10.2307/2322189"),
    ("http://dx.doi.org/10.2307/2322189),", "10.2307/2322189"),
    ("DOI: 10.1016/0022-314X(76)90012-2", "10.1016/0022-314x(76)90012-2"),
    ("https://doi.org/10.1016%2F0022-314X%2876%2990012-2", "10.1016/0022-314x(76)90012-2"),
    ("not a doi", None),
])
def test_doi(raw, want):
    assert I.normalize("doi", raw) == want


@pytest.mark.parametrize("raw,want,ver", [
    ("arXiv:2109.03562v3", "2109.03562", "v3"),
    ("https://arxiv.org/abs/2109.03562", "2109.03562", ""),
    ("https://arxiv.org/pdf/2109.03562v2.pdf", "2109.03562", "v2"),
    ("math/0309224", "math/0309224", ""),
    ("arXiv:math.NT/0309224v1", "math.nt/0309224", "v1"),
    ("10.48550/arXiv.2109.03562", "2109.03562", ""),
    ("1907.06422", "1907.06422", ""),
])
def test_arxiv(raw, want, ver):
    assert I.normalize("arxiv", raw) == want
    assert I.arxiv_version(raw) == ver


def test_doi_derives_arxiv_and_zenodo():
    ids = I.add({}, "doi", "https://doi.org/10.48550/arXiv.2109.03562")
    assert ids["arxiv"] == ["2109.03562"]
    ids = I.add({}, "zenodo", "https://zenodo.org/records/17654321")
    assert ids["zenodo"] == ["17654321"] and ids["doi"] == ["10.5281/zenodo.17654321"]
    assert I.add({}, "doi", "10.5281/zenodo.17654321")["zenodo"] == ["17654321"]


@pytest.mark.parametrize("scheme,raw,want", [
    ("openalex", "https://openalex.org/W2741809807", "W2741809807"),
    ("openalex", "openalex:a5023888391", "A5023888391"),
    ("openalex", "W2741809807", "W2741809807"),
    ("s2", "https://www.semanticscholar.org/paper/On-the-3x%2B1-problem/" + "a" * 40, "a" * 40),
    ("s2", "CorpusId: 123456", "CorpusId:123456"),
    ("zbmath", "Zbl 0346.10009", "0346.10009"),
    ("zbmath", "https://zbmath.org/?q=an:0346.10009", "0346.10009"),
    ("mr", "MR0412090", "412090"),
    ("mr", "MR 1282821", "1282821"),
    ("hal", "https://hal.science/hal-01234567v2", "hal-01234567"),
    ("isbn", "ISBN 978-0-8218-4940-8", "9780821849408"),
    ("isbn", "0-8218-4940-1", None),          # bad ISBN-10 checksum
    ("isbn", "0306406152", "9780306406157"),  # ISBN-10 -> ISBN-13
    ("orcid", "https://orcid.org/0000-0002-1825-0097", "0000-0002-1825-0097"),
    ("orcid", "0000-0002-1694-233x", "0000-0002-1694-233X"),
    ("orcid", "0000-0002-1825-0098", None),   # checksum
    ("oeis", "https://oeis.org/A006577", "A006577"),
    ("stacks", "https://stacks.math.columbia.edu/tag/01ZM", "01ZM"),
    ("stacks", "stacks: 0a3b", "0A3B"),
    ("stacks", "LEAN", None),
    ("lean", "`Nat.Prime.two_le`", "Nat.Prime.two_le"),
    ("lean", "lean:_root_.Collatz.cycle_bound", "Collatz.cycle_bound"),
    ("lean", "not a name!", None),
    ("github", "https://github.com/google-deepmind/formal-conjectures.git", "google-deepmind/formal-conjectures"),
    ("github", "git@github.com:AxiomMath/Stacks", "axiommath/stacks"),
    ("github", "https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/X.lean#L3", "leanprover-community/mathlib4"),
    ("principia", "see n-3614b91a23.", "n-3614b91a23"),
    ("principia", "part think-fb1a171754a8", "think-fb1a171754a8"),
    ("url", "https://www.Example.org/a/b/?utm_source=x&id=3#frag", "https://example.org/a/b?id=3"),
    ("email", "mailto:Someone@Uni.EDU", "someone@uni.edu"),
])
def test_schemes(scheme, raw, want):
    assert I.normalize(scheme, raw) == want


def test_find_all_in_running_text():
    t = ("Applegate and Lagarias, Math. Comp. 64 (1995), doi:10.1090/S0025-5718-1995-1282821-6; see also "
         "arXiv:math/0309224v2 and https://arxiv.org/abs/2109.03562. MR1282821, Zbl 0820.11009. OEIS A006577. "
         "ORCID 0000-0002-1825-0097, contact someone@uni.edu, code at https://github.com/foo/bar. Our n-3614b91a23 "
         "and https://example.org/page?utm_medium=x.")
    ids = I.find_all(t, url_fallback=True)
    assert ids["doi"] == ["10.1090/s0025-5718-1995-1282821-6"]
    assert ids["arxiv"] == ["math/0309224", "2109.03562"]
    assert ids["mr"] == ["1282821"] and ids["zbmath"] == ["0820.11009"] and ids["oeis"] == ["A006577"]
    assert ids["orcid"] == ["0000-0002-1825-0097"] and ids["github"] == ["foo/bar"]
    assert ids["principia"] == ["n-3614b91a23"] and ids["email"] == ["someone@uni.edu"]
    assert ids["url"] == ["https://example.org/page"]  # the arXiv/GitHub URLs are claimed by their schemes
    assert "email" not in I.exportable(ids)


def test_bare_numbers_are_not_arxiv_in_prose():
    assert "arxiv" not in I.find_all("the ratio 1234.5678 and 3x+1 in 1976")


def test_strong_ids_and_merge():
    ids = I.merge({"doi": ["10.2307/2322189"]}, {"openalex": ["W1", "A5023888391"], "arxiv": "arXiv:2109.03562v1"})
    assert I.strong_ids(ids) == [("doi", "10.2307/2322189"), ("arxiv", "2109.03562")]  # W1 too short, A is a person
    assert I.strong_ids(I.merge({"openalex": ["W2741809807"]})) == [("openalex", "W2741809807")]


@pytest.mark.parametrize("q,want", [
    ("doi:10.2307/2322189", ("doi", "10.2307/2322189")),
    ("10.2307/2322189", ("doi", "10.2307/2322189")),
    ("https://doi.org/10.2307/2322189", ("doi", "10.2307/2322189")),
    ("arXiv:2109.03562v3", ("arxiv", "2109.03562")),
    ("2109.03562", ("arxiv", "2109.03562")),
    ("https://arxiv.org/pdf/2109.03562v1", ("arxiv", "2109.03562")),
    ("0000-0002-1825-0097", ("orcid", "0000-0002-1825-0097")),
    ("01ZM", ("stacks", "01ZM")),
    ("stacks:01ZM", ("stacks", "01ZM")),
    ("lean:Nat.Prime.two_le", ("lean", "Nat.Prime.two_le")),
    ("n-3614b91a23", ("principia", "n-3614b91a23")),
    ("A006577", ("oeis", "A006577")),
    ("oa:W2741809807", ("openalex", "W2741809807")),
    ("1976", None), ("Terras", None), ("AbcInequalityRationals", None), ("stopping time", None), ("3x+1", None),
])
def test_parse(q, want):
    assert I.parse(q) == want


def test_url_templates():
    assert I.url("doi", "doi:10.2307/2322189") == "https://doi.org/10.2307/2322189"
    assert I.url("arxiv", "arXiv:2109.03562v2") == "https://arxiv.org/abs/2109.03562"
    assert I.url("email", "a@b.org") is None
