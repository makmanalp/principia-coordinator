"""`principia lit` adapters, cache, backoff, merge and key handling, abstracts, citation chasing and years, with small fixtures (no network)."""
import io
import json
import shutil  # noqa: F401
import urllib.error

import pytest
from principia import lit
from lit_common import (ARXIV, CROSSREF, SE, ZB, net)  # noqa: F401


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
        assert lit.main([s, "collatz"]) == 1
        out = capsys.readouterr().err.strip()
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
        if "export.arxiv.org" not in url:  # keyless arXiv id_list enrichment is the one unkeyed host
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
    assert any(l.startswith("skipped:") and "mo" in l and "(HTTP 400)" in l for l in out)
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
    monkeypatch.setattr(lit, "local_roots", lambda *a, **k: corpus)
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
    se = [{"items": []}, {"items": []}, SE, {"items": []}]
    n = net({"api.stackexchange.com": lambda: se.pop(0)})
    assert lit.search("mse", "coalescence of Collatz trajectories merging", 3)
    assert "q=coalescence%20Collatz&" in n.calls[2][0]  # dropped "merging", then "trajectories"


# ---------------------------------------------------------------- abstracts

def test_openalex_inverted_index_rebuild_and_select(net):
    inv = {"Collatz": [0, 4], "orbits": [1], "are": [2], "bounded": [3], "again": [5]}
    assert lit.openalex_abstract(inv) == "Collatz orbits are bounded Collatz again"
    assert lit.openalex_abstract(None) == ""
    n = net({"api.openalex.org": {"results": [dict(OPENALEX["results"][0], abstract_inverted_index=inv)]}})
    h = lit.src_openalex("tao", 3, {"anon": True})
    assert h[0]["abstract"] == "Collatz orbits are bounded Collatz again"
    assert "abstract_inverted_index" in n.calls[0][0]


def test_crossref_jats_stripped():
    j = "<jats:title>Abstract</jats:title><jats:p>We show that <jats:italic>almost</jats:italic> all orbits &amp; more.</jats:p>"
    h = lit.hit("crossref", "T", abstract=j)
    assert h["abstract"] == "We show that almost all orbits & more."
    assert len(lit.hit("x", "T", abstract="word " * 1000)["abstract"]) <= lit.ABSTRACT_MAX + 1


def test_arxiv_and_zbmath_abstracts(net):
    net({"export.arxiv.org": ARXIV})
    assert lit.search("arxiv", "Tao almost all", 3)[0]["abstract"] == "Define the Collatz map ..."
    zb = json.loads(json.dumps(ZB))
    zb["result"][0]["editorial_contributions"] = [
        {"text": "zbMATH Open Web Interface contents unavailable due to conflicting licenses."},
        {"text": "The authors bound the stopping time."}]
    net({"api.zbmath.org": zb})
    hs = lit.search("zbmath", "stopping time 3x+1", 3, refresh=True)
    assert hs[0]["abstract"] == "The authors bound the stopping time." and hs[1]["abstract"] == ""


def test_preview_cuts_at_word_boundary():
    t = "alpha beta gamma delta " * 30
    p = lit.preview(t, 50)
    assert len(p) <= 51 and p.endswith("\u2026") and not p[:-1].endswith("alp") and p[:-1].split()[-1] in t.split()
    assert lit.preview("short text", 50) == "short text"


def test_fmt_full_preview_full_and_no_abstract():
    h = lit.hit("arxiv", "Title", year=2020, arxiv="2001.00001", abstract="word " * 200)
    out = lit.fmt_full(h, width=80).splitlines()
    assert out[0].startswith("[arxiv] 2020") and len(out) >= 2 and sum(len(l) for l in out[1:]) < 330
    full = lit.fmt_full(h, full=True, width=80).splitlines()
    assert len(full) > 5 and all(len(l) <= 80 for l in full)
    no = lit.fmt_full(lit.hit("arxiv", "T", arxiv="2001.00002"))
    assert no.splitlines()[1].strip() == "(no abstract)"
    assert "\n" not in lit.fmt_full(lit.hit("LOCAL", "T", id="x"))  # local/code hits get no placeholder


OA_ENRICH = {"results": [{"doi": "https://doi.org/10.1017/fmp.2022.8", "abstract_inverted_index": {"Real": [0], "abstract": [1]}}]}


def test_enrichment_merges_by_doi_and_is_cached(net):
    n = net({"api.openalex.org": OA_ENRICH})
    hs = [lit.hit("crossref", "A", doi="10.1017/FMP.2022.8"), lit.hit("crossref", "B", doi="10.1/none"),
          lit.hit("LOCAL", "C", doi="10.1/loc", id="c"), lit.hit("crossref", "D", doi="10.1/has", abstract="Mine")]
    lit.enrich(hs)
    assert hs[0]["abstract"] == "Real abstract" and hs[1]["abstract"] == "" and hs[3]["abstract"] == "Mine"
    assert "filter=doi%3A" in n.calls[0][0] and "10.1/loc" not in n.calls[0][0]
    k = len(n.calls)
    again = [lit.hit("crossref", "A", doi="10.1017/FMP.2022.8"), lit.hit("crossref", "B", doi="10.1/none")]
    lit.enrich(again)
    assert again[0]["abstract"] == "Real abstract" and len(n.calls) == k  # served from the cache


def test_enrichment_arxiv_id_list_and_s2_batch(net, monkeypatch):
    n = net({"export.arxiv.org": ARXIV, "api.openalex.org": {"results": []}})
    h = [lit.hit("hex", "T", arxiv="1909.03562v2")]
    lit.enrich(h)
    assert h[0]["abstract"] == "Define the Collatz map ..." and any("id_list=1909.03562" in c[0] for c in n.calls)
    monkeypatch.setattr(lit, "_conf", lambda: {"s2_key": "k"})
    n = net({"semanticscholar.org/graph/v1/paper/batch": [{"abstract": "From S2"}, None]})
    hs = [lit.hit("crossref", "A", doi="10.5/a"), lit.hit("crossref", "B", doi="10.5/b")]
    lit.enrich(hs, refresh=True)
    assert hs[0]["abstract"] == "From S2" and hs[1]["abstract"] == ""
    assert json.loads(n.calls[0][2])["ids"] == ["DOI:10.5/a", "DOI:10.5/b"]


def test_main_default_brief_and_no_enrich(net, capsys):
    n = net({"api.crossref.org": CROSSREF, "api.openalex.org": OA_ENRICH, "export.arxiv.org": ARXIV})
    assert lit.main(["crossref", "tao", "--brief"]) == 0
    brief = capsys.readouterr().out.splitlines()
    assert brief[-1].startswith("coverage: scanned 1") and len(brief) == 3  # one-line footer
    brief = brief[:2]
    assert all(l.startswith("[crossref] ") for l in brief)
    assert not any("openalex" in c[0] or "export.arxiv" in c[0] for c in n.calls)
    assert lit.main(["crossref", "tao", "--no-enrich"]) == 0
    out = capsys.readouterr().out.splitlines()
    assert out[1].strip() == "(no abstract)" and not any("openalex" in c[0] for c in n.calls)
    assert lit.main(["crossref", "tao"]) == 0
    out = capsys.readouterr().out
    assert "Real abstract" in out and any("openalex" in c[0] for c in n.calls)
    assert lit.main(["crossref", "tao", "--json"]) == 0
    assert all("abstract" in h for h in json.loads(capsys.readouterr().out)["hits"])


# ---- citation chasing (OpenAlex, keyless) and SE question bodies

def _w(i, title, cites, date="2020-01-01"):
    return {"id": f"https://openalex.org/W{i}", "doi": f"https://doi.org/10.1/x{i}", "display_name": title,
            "publication_year": int(date[:4]), "publication_date": date, "cited_by_count": cites,
            "authorships": [{"author": {"display_name": "A B"}}], "ids": {},
            "primary_location": {"source": {"display_name": "J"}},
            "abstract_inverted_index": {"We": [0], "prove": [1], "it": [2]}}


def test_oa_resolve_forms(net):
    n = net({"/works/doi:10.48550/arxiv.2105.14697": {"id": "https://openalex.org/W9", "display_name": "T",  # noqa: F841
                                                      "publication_year": 2021, "referenced_works": ["https://openalex.org/W1"]},
             "/works/doi:10.1017/fmp.2022.8": {"id": "https://openalex.org/W7", "display_name": "U", "publication_year": 2022},
             "search=collatz%20orbits": {"results": [{"id": "https://openalex.org/W5", "display_name": "Best",
                                                      "publication_year": 2020, "referenced_works": []}]}})
    for q in ("arXiv:2105.14697", "2105.14697v2", "https://arxiv.org/abs/2105.14697"):
        assert lit.oa_resolve(q)[0] == "W9"
    assert lit.oa_resolve("2105.14697")[1] == ["W1"]
    assert lit.oa_resolve("https://doi.org/10.1017/FMP.2022.8")[0] == "W7"
    assert lit.oa_resolve("W123") == ("W123", None, "W123")
    w, _, label = lit.oa_resolve("collatz orbits")
    assert w == "W5" and "Best" in label


def test_cites_filter_and_sort(net):
    n = net({"/works/doi:": {"id": "https://openalex.org/W9", "display_name": "T", "publication_year": 2021},
             "filter=cites%3AW9": {"results": [_w(1, "Citer", 12)]}})
    h = lit.search("cites", "arXiv:2105.14697", 3)
    assert h[0]["title"] == "Citer" and h[0]["abstract"] == "We prove it" and "[cited 12]" in h[0]["snippet"]
    assert "sort=cited_by_count%3Adesc" in n.calls[-1][0]
    lit.search("cites", "W9", 3, {"sort": "date"}, refresh=True)
    assert "sort=publication_date%3Adesc" in n.calls[-1][0]


def test_refs_batches_and_sorts(net, monkeypatch):
    monkeypatch.setattr(lit, "OA_BATCH", 2)
    refs = [f"https://openalex.org/W{i}" for i in range(1, 6)]
    n = net({"/works/doi:": {"id": "https://openalex.org/W9", "display_name": "T", "publication_year": 2021,
                             "referenced_works": refs},
             "openalex_id%3AW1%7CW2": {"results": [_w(1, "a", 5), _w(2, "b", 50)]},
             "openalex_id%3AW3%7CW4": {"results": [_w(3, "c", 7, "2023-05-05"), _w(4, "d", 1)]},
             "openalex_id%3AW5": {"results": [_w(5, "e", 9)]}})
    h = lit.search("refs", "10.1234/abc", 3)
    assert [x["title"] for x in h] == ["b", "e", "c"]
    assert len([c for c in n.calls if "openalex_id" in c[0]]) == 3
    assert lit.search("refs", "10.1234/abc", 1, {"sort": "date"}, refresh=True)[0]["title"] == "c"


def test_cites_no_match_and_s2_hint(net, capsys):
    net({"search=nothing": {"results": []}})
    with pytest.raises(lit.Unavailable):
        lit.search("cites", "nothing", 3)
    with pytest.raises(lit.Unavailable) as e:
        lit.search("s2", "x", 3, {"cites": True})
    assert "lit cites" in str(e.value)


def test_stackexchange_question_body(net):
    body = "<p>Let <b>T</b> be the map.</p>" + "x " * 1000
    n = net({"/questions/394553": {"items": [{"question_id": 394553, "body": body}]}, "search/excerpts": SE})
    h = lit.search("mo", "tao collatz", 3)
    assert h[0]["abstract"].startswith("Let T be the map.") and "<p>" not in h[0]["abstract"]
    assert len(h[0]["abstract"]) <= lit.ABSTRACT_MAX + 1
    assert "filter=withbody" in n.calls[-1][0]


def test_long_query_hint():
    from principia import lit
    long_q = "Collatz stopping time residue classes density exceeding large deviation"
    assert lit.long_query_hint(long_q, "all").startswith("hint: ")
    assert lit.long_query_hint(long_q, "arxiv")
    assert lit.long_query_hint(long_q, "s2") == ""
    assert lit.long_query_hint('"stopping time" Collatz density', "all") == ""
    assert lit.long_query_hint("au:Terras ti:stopping time density residue classes extra", "zbmath") == ""
    assert lit.long_query_hint('Collatz "a b c d e f g" density', "all") == ""


# ---------------------------------------------------------------- date windows (#287)
def test_years_parsing_and_windows():
    assert lit.parse_years("1970-1990") == (1970, 1990) and lit.parse_years("1985") == (1985, 1985)
    assert lit.parse_years("1990-") == (1990, None) and lit.parse_years("-1990") == (None, 1990)
    assert lit.parse_years(None) is None
    with pytest.raises(ValueError):
        lit.parse_years("last year")
    assert lit.year_window({"years": "2000-2020", "date_from": "2005-03-01"}) == (2005, 2020)
    assert lit.year_window({}) is None


def test_filter_years_drops_outside_and_undated():
    hs = [lit.hit("x", "a", year=1976), lit.hit("x", "b", year=2020), lit.hit("x", "c")]
    kept, out, und = lit.filter_years(hs, (1970, 1990))
    assert [h["title"] for h in kept] == ["a"] and (out, und) == (1, 1)
    assert lit.filter_years(hs, None)[0] == hs


def test_arxiv_gets_a_real_date_filter(net):
    n = net({"export.arxiv.org": ARXIV})
    lit.search("arxiv", "Tao almost all", 3, {"years": "2019-2020"})
    assert "submittedDate%3A%5B201901010000%20TO%20202012312359%5D" in n.calls[0][0]
    n2 = net({"export.arxiv.org": ARXIV})
    lit.search("arxiv", "Tao almost all", 3, {"date_from": "2019-09-01", "date_to": "2019-10-02"})
    assert "submittedDate%3A%5B201909010000%20TO%20201910022359%5D" in n2.calls[0][0]
    n3 = net({"export.arxiv.org": ARXIV})
    lit.search("arxiv", "Tao almost all", 3)
    assert "submittedDate" not in n3.calls[0][0]
