"""`principia lit` adapters, cache, backoff, merge and key handling with small fixtures (no network)."""
import io
import json
import urllib.error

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
LOOGLE = {"count": 1, "hits": [{"name": "Nat.Prime.two_le", "type": " {p : ℕ} (hp : p.Prime) : 2 ≤ p",
                                "module": "Mathlib.Data.Nat.Prime.Defs", "doc": None}]}
LEANSEARCH = [[{"result": {"name": ["Even", "add"], "module_name": ["Mathlib", "Algebra"], "signature": "Even a → Even b → Even (a + b)",
                           "informal_name": "Sum of evens is even"}, "distance": 0.2}]]
OEIS = [{"number": 6577, "name": "Number of halving and tripling steps to reach 1 in '3x+1' problem.",
         "data": "0,1,7,2,5,8,16,3,19", "keyword": "nonn,nice", "author": "_N. J. A. Sloane_"}]
S2 = {"data": [{"paperId": "abc", "title": "Almost all orbits", "year": 2019, "authors": [{"name": "Terence Tao"}],
                "externalIds": {"ArXiv": "1909.03562", "DOI": "10.1017/FMP.2022.8"}, "url": "https://s2/abc",
                "tldr": {"text": "Collatz orbits"}}]}
S2RECS = {"recommendedPapers": [{"paperId": "def", "title": "Krasikov-Lagarias bounds", "year": 2003,
                                 "authors": [{"name": "Ilia Krasikov"}], "externalIds": {}, "url": "https://s2/def"}]}
OPENALEX = {"results": [{"id": "https://openalex.org/W1", "doi": "https://doi.org/10.1017/fmp.2022.8",
                         "display_name": "Almost all orbits", "publication_year": 2022,
                         "authorships": [{"author": {"display_name": "Terence Tao"}}],
                         "primary_location": {"source": {"display_name": "Forum of Mathematics, Pi"}}}]}
EXA = {"results": [{"title": "Almost all orbits", "url": "https://arxiv.org/abs/1909.03562v5",
                    "publishedDate": "2019-09-08", "author": "Terence Tao", "highlights": ["Collatz map."]}]}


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
    monkeypatch.setattr(lit, "local_roots", lambda: [])  # never search the real workspace in unit tests
    for _, envs in lit.KEYS.values():
        for e in envs:
            monkeypatch.delenv(e, raising=False)

    def install(routes):
        n = Net(routes)
        monkeypatch.setattr(lit, "_urlopen", n)
        return n
    return install


def test_arxiv_parses_atom_and_builds_query(net):
    n = net({"export.arxiv.org": ARXIV})
    h = lit.search("arxiv", "Tao almost all", 3)
    assert h[0]["arxiv"] == "1909.03562" and h[0]["year"] == 2019 and h[0]["authors"] == ["Terence Tao"]
    assert "Almost all orbits of the Collatz map attain almost bounded values" == h[0]["title"]
    assert "all%3ATao%20AND%20all%3Aalmost" in n.calls[0][0]
    assert lit._arxiv_query('ti:collatz AND au:tao') == 'ti:collatz AND au:tao'


def test_zbmath_msc_filter_and_withheld_records(net):
    n = net({"api.zbmath.org": ZB})
    h = lit.search("zbmath", "stopping time", 5, {"msc": "11B83"})
    assert "cc%3A11B83" in n.calls[0][0]
    assert h[0]["doi"] == "10.1090/s0025-5718-02-01425-4" and h[0]["authors"][1] == "Lagarias, Jeffrey C."
    assert h[1]["title"].startswith("(title withheld") and h[1]["authors"] == ["Lagarias"]
    assert "Am. Math. Mon. 92 (1985)" in h[1]["snippet"]


def test_stackexchange_excerpt_and_backoff_recorded(net):
    n = net({"api.stackexchange.com": SE})
    h = lit.search("mo", "tao collatz", 3)
    assert "site=mathoverflow" in n.calls[0][0]
    assert h[0]["url"] == "https://mathoverflow.net/q/394553" and "<span" not in h[0]["snippet"]
    assert h[0]["title"] == "Summary of “Almost All Orbits”"
    assert (lit.CACHE / "_se_backoff").exists()


def test_oeis_crossref_loogle_leansearch(net):
    net({"oeis.org": OEIS, "api.crossref.org": CROSSREF, "loogle": LOOGLE, "leansearch.net": LEANSEARCH})
    o = lit.search("oeis", "collatz steps", 2)[0]
    assert o["id"] == "A006577" and o["authors"] == ["N. J. A. Sloane"]
    c = lit.search("crossref", "tao collatz", 2)
    assert c[0]["arxiv"] == "arXiv.1909.03562".split(".", 1)[1] and c[1]["doi"] == "10.1017/fmp.2022.8"
    assert lit.search("loogle", "Nat.Prime", 2)[0]["id"] == "Nat.Prime.two_le"
    ls = lit.search("leansearch", "sum of evens", 2)[0]
    assert ls["id"] == "Even.add" and "Sum of evens" in ls["snippet"]


def test_oeis_cloudflare_is_one_line(net):
    net({"oeis.org": urllib.error.HTTPError("u", 403, "Forbidden", {}, io.BytesIO(b""))})
    with pytest.raises(lit.Unavailable, match="Cloudflare"):
        lit.search("oeis", "1,1,2,5,14", 2)


def test_cache_hit_and_refresh(net):
    n = net({"loogle": LOOGLE})
    lit.search("loogle", "Nat.Prime", 2)
    lit.search("loogle", "Nat.Prime", 2)
    assert len(n.calls) == 1
    lit.search("loogle", "Nat.Prime", 3)  # other params: other key
    lit.search("loogle", "Nat.Prime", 2, refresh=True)
    assert len(n.calls) == 3


def test_cache_expires(net, monkeypatch):
    n = net({"loogle": LOOGLE})
    lit.search("loogle", "Nat.Prime", 2)
    real = lit.time.time
    monkeypatch.setattr(lit.time, "time", lambda: real() + lit.TTL + 5)
    lit.search("loogle", "Nat.Prime", 2)
    assert len(n.calls) == 2


def test_backoff_on_429_then_success(net, monkeypatch):
    sleeps = []
    monkeypatch.setattr(lit, "SLEEP", sleeps.append)
    seq = [urllib.error.HTTPError("u", 429, "Too Many", {}, io.BytesIO(b"")),
           urllib.error.HTTPError("u", 503, "Unavailable", {}, io.BytesIO(b"")), LOOGLE]
    net({"loogle": lambda: seq.pop(0)})
    assert lit.search("loogle", "x", 1)[0]["id"] == "Nat.Prime.two_le"
    assert sleeps == [2.0, 4.0]


def test_404_not_retried(net):
    n = net({"loogle": urllib.error.HTTPError("u", 404, "Not Found", {}, io.BytesIO(b""))})
    with pytest.raises(urllib.error.HTTPError):
        lit.search("loogle", "x", 1)
    assert len(n.calls) == 1


def test_keyed_sources_without_key(net, capsys):
    n = net({})
    for s in ("s2", "openalex", "exa"):
        with pytest.raises(lit.Unavailable, match="no key configured"):
            lit.search(s, "collatz", 2)
        assert lit.main([s, "collatz"]) == 0
        out = capsys.readouterr().out.strip()
        assert out.count("\n") == 0 and "no key configured" in out
    assert n.calls == []


def test_keys_go_in_headers_only_never_in_output_or_cache(net, monkeypatch, capsys):
    secret = "SEKRIT-123"
    monkeypatch.setattr(lit, "_conf", lambda: {"s2_key": secret, "openalex_key": secret, "exa_key": secret})
    n = net({"api.semanticscholar.org/recommendations": S2RECS, "api.semanticscholar.org": S2,
             "api.openalex.org": OPENALEX, "api.exa.ai": EXA})
    for argv in (["s2", "tao"], ["s2", "arXiv:1909.03562", "--recs"], ["openalex", "tao"], ["exa", "tao"],
                 ["all", "tao", "--sources", "s2,openalex,exa", "--json"]):
        assert lit.main(argv) == 0
    out = capsys.readouterr().out
    assert secret not in out and "Krasikov" in out
    for url, headers, body in n.calls:
        assert secret not in url and (body is None or secret.encode() not in body)
        assert secret in json.dumps(headers)
    for f in lit.CACHE.iterdir():
        assert secret not in f.read_text()
    exa = [c for c in n.calls if "exa.ai" in c[0]][0]
    assert json.loads(exa[2])["category"] == "research paper"


def test_env_key_beats_config(net, monkeypatch):
    monkeypatch.setenv("S2_API_KEY", "envkey")
    monkeypatch.setattr(lit, "_conf", lambda: {"s2_key": "cfgkey"})
    assert lit.key_for("s2") == "envkey" and lit.ready("s2") == "key configured"


def test_merge_dedupes_doi_arxiv_and_title():
    a = [lit.hit("arxiv", "Almost all orbits of the Collatz map attain almost bounded values", arxiv="1909.03562v5")]
    c = [lit.hit("crossref", "Almost all orbits of the Collatz map attain almost bounded values",
                 doi="10.48550/arXiv.1909.03562"),
         lit.hit("crossref", "Almost all orbits of the Collatz map attain almost bounded values", doi="10.1017/fmp.2022.8"),
         lit.hit("crossref", "Something else entirely here", doi="10.1/x")]
    m = lit.merge([a, c])
    assert [h["source"] for h in m] == ["arxiv+crossref", "crossref"]
    assert m[0]["doi"] == "10.48550/arxiv.1909.03562"


def test_all_fanout_merges_and_reports_failures(net, capsys):
    net({"export.arxiv.org": ARXIV, "api.crossref.org": CROSSREF, "api.zbmath.org": ZB,
         "api.stackexchange.com": urllib.error.HTTPError("u", 400, "Bad", {}, io.BytesIO(b""))})
    assert lit.main(["all", "tao", "collatz", "--n", "5"]) == 0
    out = capsys.readouterr().out.splitlines()
    assert out[0].startswith("[arxiv+crossref] 2019 Tao: Almost all orbits")
    assert any(l.startswith("note: mo: HTTPError") for l in out)
    assert all(l.count("\n") == 0 for l in out)


def test_one_line_format():
    h = lit.hit("zbmath", "T" * 300, year="2003", authors=["Applegate, David", "Lagarias, J.", "X Y"],
                id="zbl:1", snippet="s" * 500)
    line = lit.fmt(h)
    assert "\n" not in line and line.startswith("[zbmath] 2003 Applegate, Lagarias+: ") and len(line) < 280


@pytest.mark.network
def test_live_keyless_smoke():
    for s, q in (("arxiv", "Collatz Tao almost bounded"), ("zbmath", "Collatz"), ("loogle", "Nat.Prime, Nat.factorial")):
        assert lit.search(s, q, 2, refresh=True), s


@pytest.fixture
def corpus(tmp_path):
    w = tmp_path / "work"
    (w / "library" / "monks2006").mkdir(parents=True)
    (w / "library" / "monks2006" / "summary.md").write_text("# Monks 2006\nSufficient sets for the 3x+1 graph.\n")
    (w / "memo.md").write_text("Nothing here.\nKrasikov and Lagarias bound predecessor density by x^0.84.\n")
    (w / "data.csv").write_text("Krasikov Lagarias predecessor density\n")  # not a searched file type
    nc = tmp_path / "notes_cache"
    nc.mkdir()
    (nc / "findings--p1.md").write_text(
        "## Predecessor counts\n\n<a id=\"n-0123456789\"></a>*date*\n\nThe predecessor density of Krasikov.\n"
        "## Other note\n\n<a id=\"n-aaaaaaaaaa\"></a>*date*\n\nUnrelated Lagarias remark.\n")
    return [(w, "work"), (nc, "note")]


@pytest.mark.parametrize("use_rg", [True, False])
def test_local_search_ranks_files_and_notes(corpus, monkeypatch, use_rg):
    import shutil
    if not use_rg:
        monkeypatch.setattr(shutil, "which", lambda name: None)
    elif not shutil.which("rg"):
        pytest.skip("rg not installed")
    h = lit.local_search("Krasikov Lagarias predecessor density", 5, roots=corpus)
    ids = [x["id"] for x in h]
    assert ids[0].endswith("memo.md:2") and "n-0123456789" in ids and "n-aaaaaaaaaa" not in ids
    assert not any("data.csv" in i for i in ids)
    note = h[ids.index("n-0123456789")]
    assert note["title"] == "Predecessor counts" and note["source"] == "LOCAL"
    assert lit.fmt(h[0]).startswith("[LOCAL] ") and "\n" not in lit.fmt(h[0])


def test_cache_search_and_all_local_only(net, corpus, monkeypatch, capsys):
    net({"export.arxiv.org": ARXIV})
    lit.search("arxiv", "tao collatz", 3)
    c = lit.cache_search("Tao almost all orbits Collatz")
    assert c and c[0]["source"] == "CACHE:arxiv" and c[0]["arxiv"] == "1909.03562"
    assert lit.cache_search("Krasikov predecessor density") == []
    monkeypatch.setattr(lit, "local_roots", lambda: corpus)
    n = net({})  # --local-only must not touch the network
    assert lit.main(["all", "Tao", "almost", "all", "orbits", "Collatz", "--local-only"]) == 0
    out = capsys.readouterr().out
    assert out.startswith("[CACHE:arxiv] 2019 Tao") and n.calls == []


def test_fallbacks_when_and_query_is_empty(net):
    empty = b"<feed xmlns='http://www.w3.org/2005/Atom'></feed>"
    arx = [empty, ARXIV]
    n = net({"export.arxiv.org": lambda: arx.pop(0),
             "api.zbmath.org": urllib.error.HTTPError("u", 404, "Not Found", {}, io.BytesIO(b""))})
    assert lit.search("arxiv", "Krasikov Lagarias predecessor density", 3)[0]["arxiv"] == "1909.03562"
    assert "all%3AKrasikov%20AND%20%28all%3ALagarias%20OR%20all%3Apredecessor" in n.calls[1][0]
    assert lit.search("zbmath", "Krasikov Lagarias predecessor density", 3) == []  # 404 = no documents
    assert "Krasikov%20%26%20%28Lagarias%20%7C%20predecessor" in n.calls[-1][0]
    se = [{"items": []}, {"items": []}, SE]
    n = net({"api.stackexchange.com": lambda: se.pop(0)})
    assert lit.search("mse", "coalescence of Collatz trajectories merging", 3)
    assert "q=coalescence%20Collatz&" in n.calls[-1][0]  # dropped "merging", then "trajectories"


# ---------------------------------------------------------------- fc (local clone) and reservoir

FC_LEAN = """import Mathlib

/-- The Collatz conjecture: every positive integer reaches one. -/
@[category research open, AMS 11]
theorem collatz_conjecture : answer(sorry) := by
  sorry

theorem undocumented_thing : True := trivial

/-- Erdos problem about sums of unit fractions. -/
def erdos_straus_stub : Prop := True
"""


@pytest.fixture
def fc_clone(monkeypatch, tmp_path):
    monkeypatch.setenv("PRINCIPIA_EXT_DIR", str(tmp_path / "ext"))
    d = tmp_path / "ext" / "formal-conjectures" / "FormalConjectures" / "Wikipedia"
    d.mkdir(parents=True)
    (d / "Collatz.lean").write_text(FC_LEAN)
    return tmp_path / "ext" / "formal-conjectures"


def test_fc_without_clone_says_so(net, monkeypatch, tmp_path, capsys):
    monkeypatch.setenv("PRINCIPIA_EXT_DIR", str(tmp_path / "none"))
    assert lit.main(["fc", "collatz"]) == 1
    assert "lit fc --sync" in capsys.readouterr().out
    assert "missing" in lit.ready("fc")


def test_fc_grep_names_and_docstrings(net, fc_clone, capsys):
    h = lit.search("fc", "collatz conjecture", 5)
    assert h[0]["title"] == "collatz_conjecture" and h[0]["id"].endswith("Wikipedia/Collatz.lean:5")
    assert "every positive integer" in h[0]["snippet"] and h[0]["url"].endswith("Collatz.lean#L5")
    assert lit.search("fc", "unit fractions", 5)[0]["title"] == "erdos_straus_stub"  # docstring match
    assert lit.main(["fc", "collatz"]) == 0
    line = capsys.readouterr().out.splitlines()[0]
    assert line.startswith("[fc] FormalConjectures/Wikipedia/Collatz.lean:5  collatz_conjecture — ")
    assert line.endswith("https://github.com/google-deepmind/formal-conjectures/blob/main/"
                         "FormalConjectures/Wikipedia/Collatz.lean#L5")
    assert "present" in lit.ready("fc")


def test_fc_sync_clone_pull_and_disk_guard(monkeypatch, tmp_path, capsys):
    import shutil
    import subprocess
    monkeypatch.setenv("PRINCIPIA_EXT_DIR", str(tmp_path / "ext"))
    monkeypatch.setattr(shutil, "which", lambda n: "/usr/bin/" + n)
    calls = []

    def fake_run(cmd, **kw):
        calls.append(cmd)
        if "clone" in cmd:
            (tmp_path / "ext" / "formal-conjectures" / ".git").mkdir(parents=True)
            (tmp_path / "ext" / "formal-conjectures" / "A.lean").write_text("theorem a : True := trivial\n")
        return subprocess.CompletedProcess(cmd, 0, "", "")
    monkeypatch.setattr(subprocess, "run", fake_run)
    Usage = type("U", (), {"free": 50e9})
    monkeypatch.setattr(shutil, "disk_usage", lambda p: Usage)
    assert lit.main(["fc", "--sync"]) == 0
    assert "--depth" in calls[0] and "clone" in calls[0] and "1 .lean files" in capsys.readouterr().out
    assert lit.main(["fc", "--sync"]) == 0
    assert "pull" in calls[1]
    Usage.free = 1e9
    assert lit.main(["fc", "--sync"]) == 1 and "refusing" in capsys.readouterr().out
    assert len(calls) == 2
    assert lit.main(["arxiv", "--sync"]) == 2


RES_JS = ('const o=[],s=[{name:"mathlib",owner:"leanprover-community",fullName:"leanprover-community/mathlib",'
          'description:"The math library of Lean 4",keywords:[],homepage:"x",stars:4825,sources:[{fullName:"a/b"}]},'
          '{name:"Collatz",owner:"bob",fullName:"bob/Collatz",description:"Collatz \\"3x+1\\" experiments",'
          'keywords:["math","collatz"],homepage:"y",stars:3,dependents:[{name:"Collatz",scope:"bob",'
          'fullName:"bob/Collatz"}]},{name:"nodesc",owner:"c",fullName:"c/nodesc",keywords:[],stars:1}];export{s as a};')


def _res_net(monkeypatch, js=RES_JS, pkg=None):
    calls = []

    def fake(req, timeout):
        calls.append((req.get_method(), req.full_url))
        u = req.full_url
        if u.endswith("/_nuxt/big.js"):
            return (200, {"Content-Length": str(len(js))} if req.get_method() == "HEAD" else {}, js.encode())
        if "/_nuxt/small.js" in u:
            return 200, {"Content-Length": "100"}, b"x"
        if u.endswith("lean-lang.org/"):
            return 200, {}, b'<script src="/_nuxt/small.js"></script><link href="/_nuxt/big.js">'
        if "/api/v1/packages/bob/Collatz" in u:
            return 200, {}, json.dumps(pkg or {"fullName": "bob/Collatz", "owner": "bob", "name": "Collatz",
                                                 "description": "d", "stars": 3, "updatedAt": "2026-01-01"}).encode()
        raise AssertionError("unexpected URL " + u)
    monkeypatch.setattr(lit, "_urlopen", fake)
    return calls


def test_reservoir_index_search_and_cache(net, monkeypatch, tmp_path):
    net({})
    calls = _res_net(monkeypatch)
    assert lit.reservoir_index(load=False) is None and "not cached" in lit.ready("reservoir")
    rows = lit.reservoir_parse(RES_JS)
    assert [r[0] for r in rows] == ["leanprover-community/mathlib", "bob/Collatz", "c/nodesc"]
    assert rows[1][1] == 'Collatz "3x+1" experiments' and rows[1][2] == ["math", "collatz"] and rows[1][3] == 3
    big = "x" * 5_000_000
    _res_net(monkeypatch, js=RES_JS + "//" + big)
    h = lit.search("reservoir", "collatz", 5)
    assert h[0]["title"] == "bob/Collatz" and "3 stars" in h[0]["snippet"] and len(h) == 1
    assert lit.reservoir_index(load=False) and "cached" in lit.ready("reservoir")
    n1 = len(calls)
    assert lit.search("reservoir", "math library", 5, refresh=True)[0]["title"] == "leanprover-community/mathlib"
    assert len(calls) == n1  # index served from cache


def test_reservoir_exact_name_and_failures(net, monkeypatch, capsys):
    net({})
    _res_net(monkeypatch)
    assert lit.search("reservoir", "bob/Collatz", 3)[0]["url"].endswith("/@bob/Collatz")
    # no JS bundle large enough: one line, no traceback
    assert lit.main(["reservoir", "collatz", "--refresh"]) == 1
    assert "index not found" in capsys.readouterr().out
    net({"reservoir.lean-lang.org": urllib.error.URLError("down")})
    assert lit.main(["reservoir", "collatz", "--refresh"]) == 1
    assert "network error" in capsys.readouterr().err


def test_local_roots_include_fc_clone(fc_clone):
    assert any(r[1] == "fc" for r in lit.local_roots())
    h = lit.local_search("collatz conjecture every positive integer", 3, roots=[(fc_clone, "fc")])
    assert h and h[0]["id"].startswith("fc:FormalConjectures/Wikipedia/Collatz.lean")
