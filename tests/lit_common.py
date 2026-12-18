"""Shared fakes for the tests/test_lit*.py files: canned API responses, the fake urlopen and the `net` fixture."""
import json

import pytest
from principia import lit


ARXIV = b"""<?xml version='1.0' encoding='UTF-8'?>
<feed xmlns="http://www.w3.org/2005/Atom" xmlns:arxiv="http://arxiv.org/schemas/atom">
  <entry><id>http://arxiv.org/abs/1909.03562v5</id><title>Almost all orbits of the Collatz map attain
  almost bounded values</title><published>2019-09-08T00:00:00Z</published>
  <summary>Define the Collatz map ...</summary><author><name>Terence Tao</name></author></entry>
</feed>"""


ZB = {"result": [
    {"title": {"title": "Lower bounds for the total stopping time of \\(3x + 1\\) iterates"}, "year": "2003",
     "identifier": "1052.11017", "zbmath_url": "https://zbmath.org/2047053",
     "contributors": {"authors": [{"name": "Applegate, David", "codes": ["applegate.david"]},
                                  {"name": "Lagarias, Jeffrey C.", "codes": ["lagarias.jeffrey-c"]}]},
     "links": [{"type": "doi", "identifier": "10.1090/S0025-5718-02-01425-4"}],
     "keywords": ["3x+1 problem"], "msc": [{"code": "11B83"}], "source": {"source": "Math. Comput. 72 (2003)."}},
    {"title": {"title": "zbMATH Open Web Interface contents unavailable due to conflicting licenses."},
     "year": "1985", "identifier": "0566.10007", "zbmath_url": "https://zbmath.org/1",
     "contributors": {"authors": [{"name": "zbMATH Open Web Interface contents unavailable due to conflicting "
                                          "licenses.", "codes": ["lagarias.jeffrey-c"]}]},
     "links": [], "keywords": [], "msc": [{"code": "11B83"}],
     "source": {"source": "zbMATH Open Web Interface contents unavailable due to conflicting licenses.",
                "series": [{"short_title": "Am. Math. Mon.", "volume": "92", "year": "1985"}]}}]}


SE = {"items": [{"item_type": "question", "question_id": 394553, "title": "Summary of &ldquo;Almost All Orbits&rdquo;",
                 "excerpt": "Terence <span class=\"highlight\">Tao</span>'s 2019 paper", "score": 4,
                 "creation_date": 1622505600}], "has_more": False, "quota_remaining": 290, "backoff": 10}


CROSSREF = {"message": {"items": [
    {"DOI": "10.48550/arXiv.1909.03562", "title": ["Almost all orbits of the Collatz map attain almost bounded values"],
     "author": [{"family": "Tao", "given": "Terence"}], "issued": {"date-parts": [[2019]]}, "type": "posted-content"},
    {"DOI": "10.1017/fmp.2022.8", "title": ["Almost all orbits of the Collatz map attain almost bounded values"],
     "author": [{"family": "Tao"}], "issued": {"date-parts": [[2022]]}, "container-title": ["Forum Math. Pi"]}]}}


class Net:
    """Fake urlopen: routes by URL substring, records requests (url, headers, body)."""

    def __init__(self, routes):
        self.routes, self.calls = routes, []

    def __call__(self, req, timeout):
        self.calls.append((req.full_url, dict(req.header_items()), req.data))
        for frag, resp in self.routes.items():
            if frag in req.full_url:
                if callable(resp):
                    resp = resp()
                if isinstance(resp, Exception):
                    raise resp
                body = resp if isinstance(resp, bytes) else json.dumps(resp).encode()
                return 200, {}, body
        raise AssertionError("unexpected URL " + req.full_url)


@pytest.fixture
def net(monkeypatch, tmp_path):
    monkeypatch.setattr(lit, "CACHE", tmp_path / "lit_cache")
    monkeypatch.setattr(lit, "SLEEP", lambda s: None)
    monkeypatch.setattr(lit, "_conf", lambda: {})
    monkeypatch.setattr(lit, "_secrets_env", lambda: {})  # never read the real ~/.config/principia/secrets.env
    monkeypatch.setattr(lit, "local_roots", lambda *a, **k: [])  # never search the real workspace in unit tests
    for _, envs in lit.KEYS.values():
        for e in envs:
            monkeypatch.delenv(e, raising=False)

    def no_gh(*a, **k):
        raise FileNotFoundError("gh disabled in tests")
    monkeypatch.setattr(lit, "GH_RUN", no_gh)

    def install(routes):
        n = Net(routes)
        monkeypatch.setattr(lit, "_urlopen", n)
        return n
    return install


# ---------------------------------------------------------------- hex, rst, gh, tc

HEX = {"works": [
    {"identifier": "2612.01142", "title": "Effective Pade Measures", "abstract": "explicit bounds for Collatz m-cycle equations",
     "publishedAt": "2026-12-10 22:45:48", "authorshipMode": "mixed", "humanUnderstanding": "all", "tools": [],
     "authors": [{"name": "Hamed Sadeghi"}], "doi": None, "arxivId": None},
    {"identifier": "2612.00001", "title": "Unrelated", "abstract": "nothing here", "publishedAt": "2026-12-01 00:00:00",
     "authors": [], "tools": [{"name": "SomeModel"}]}], "page": {"has_more": False}}


RST = {"success": True, "data": {"items": [
    {"type": "papers", "id": "collatz_346", "problem_name": "collatz", "title": "Sharp thresholds",
     "excerpt": "# Sharp thresholds\n\n## Abstract\n\nFor odd x ...", "created_at": "2026-12-12T17:36:55Z",
     "path": "/papers/collatz_346"},
    {"type": "comments", "id": "c9", "excerpt": "nice", "created_at": "2026-12-11T00:00:00Z", "path": "/c/9"}]}}


GHROWS = [{"path": "FormalConjectures/Wikipedia/CollatzConjecture.lean", "url": "https://github.com/o/r/blob/x/C.lean",
           "repository": {"nameWithOwner": "google-deepmind/formal-conjectures"},
           "textMatches": [{"fragment": "# Collatz conjecture\n"}]}]


class FakeGh:
    def __init__(self, rows=GHROWS, remaining=10, fail=None):
        self.calls, self.rows, self.remaining, self.fail = [], rows, remaining, fail

    def __call__(self, argv, **kw):
        import subprocess as sp
        self.calls.append(argv)
        if argv[1:3] == ["api", "rate_limit"]:
            b = {"limit": 10, "remaining": self.remaining, "reset": 9999999999}
            return sp.CompletedProcess(argv, 0, json.dumps({"resources": {"code_search": b, "search": b, "core": b}}), "")
        if self.fail:
            return sp.CompletedProcess(argv, 1, "", self.fail)
        return sp.CompletedProcess(argv, 0, json.dumps(self.rows), "")


def _exc(fn):
    try:
        fn()
    except Exception as e:  # noqa: BLE001
        return e
    raise AssertionError("did not raise")


LTS = {"total": 2, "items": [
    {"id": "CollatzConjecture.collatz_conjecture", "title": "Collatz conjecture", "source": "Wikipedia", "kind": "open",
     "claimed": False, "solved": False, "excerpt": "Now form a sequence"},
    {"id": "mo-476598", "title": "Reframing Collatz", "source": "MathOverflow (not formalized)", "kind": "unformalized",
     "claimed": True, "solved": False, "excerpt": "meromorphic"}]}
