"""work/corpus/fresh.py new sources (zbMATH, Crossref, S2, OSF, figshare) and Zenodo twins: offline fixtures shaped like each API's response (#359)."""
import json
import importlib.util
import re
import sys
import time
from pathlib import Path

import pytest  # noqa: F401

D = Path(__file__).resolve().parent.parent / "work" / "corpus"
sys.path.insert(0, str(D))
spec = importlib.util.spec_from_file_location("fresh_src", D / "fresh.py")
fresh = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fresh)


def feed(monkeypatch, routes):
    """fresh.fetch -> canned JSON by URL substring (first match); records the URLs."""
    seen = []

    def fake(src, u, headers=None):
        src.calls += 1
        seen.append((u, headers))
        for k, v in routes.items():
            if k in u:
                return json.dumps(v).encode()
        return b""
    monkeypatch.setattr(fresh, "fetch", fake)
    monkeypatch.setattr(fresh, "fetch_record", lambda src, u, rid: fake(src, u))
    return seen


def run(runner, since="2026-12-01", known=None):
    col = fresh.Collector(known or fresh.Known(), 2025, since)
    s = fresh.Src("t")
    runner(col, s)
    return col, s


def test_zbmath_keeps_new_entries_by_datestamp(monkeypatch):
    r = lambda ident, title, ds, **kw: dict(identifier=ident, id=1, year=2026, datestamp=ds, title=dict(title=title), keywords=[], links=[dict(type="doi", identifier=kw.get("doi", ""))],
                                            contributors=dict(authors=[dict(name="Doe, J.")]), source=dict(source="Integers 26"), editorial_contributions=[dict(text="Collatz map and the 3x+1 problem.")])
    feed(monkeypatch, {"zbmath": {"result": [r("7001.1", "A note on the Collatz conjecture", "2026-12-10T00:00:00Z", doi="10.1/new"),
                                             r("7000.9", "Old Collatz entry", "2026-06-01T00:00:00Z")]}})
    col, s = run(fresh.run_zbmath)
    assert [c["doi"] for c in col.C.values()] == ["10.1/new"] and s.status == "ok"
    assert list(col.C) == ["doi:10.1/new"]


def test_zbmath_record_without_doi_still_gets_a_key(monkeypatch):
    feed(monkeypatch, {"zbmath": {"result": [dict(identifier="7002.2", year="2026", datestamp="2026-12-11T00:00:00Z", title=dict(title="Collatz orbits"), links=[], contributors={}, keywords=[])]}})
    col, _ = run(fresh.run_zbmath)
    assert list(col.C) == ["zbl:7002.2"]


def test_crossref_since_index_date_and_claimed_proofs_kept(monkeypatch):
    item = dict(DOI="10.9/x1", title=["A complete proof of the Collatz conjecture"], issued={"date-parts": [[2026, 12, 3]]}, author=[dict(given="A", family="B")],
                abstract="<jats:p>We prove the <b>Collatz</b> conjecture.</jats:p>", **{"container-title": ["Some Journal"]})
    seen = feed(monkeypatch, {"api.crossref.org": {"message": {"items": [item]}}})
    col, _ = run(fresh.run_crossref)
    assert "from-index-date%3A2026-12-01" in seen[0][0] and list(col.C) == ["doi:10.9/x1"]
    assert "<" not in col.C["doi:10.9/x1"]["abstract"]


def test_s2_skipped_without_key_and_does_not_block_last_ok(monkeypatch):
    monkeypatch.setattr(fresh, "_key", lambda name: None)
    seen = feed(monkeypatch, {})
    col, s = run(fresh.run_s2)
    assert s.status == "skipped" and not seen and "no s2 key" in s.line()


def test_s2_bulk_with_key_header(monkeypatch):
    monkeypatch.setattr(fresh, "_key", lambda name: "k-test-0000")
    seen = feed(monkeypatch, {"search/bulk": {"data": [dict(paperId="p1", title="Collatz dynamics", year=2026, externalIds=dict(DOI="10.2/y", ArXiv="2612.00001"), authors=[dict(name="C D")], abstract="x")]}})
    col, s = run(fresh.run_s2)
    assert list(col.C) == ["ax:2612.00001"] and seen[0][1] == {"x-api-key": "k-test-0000"} and "2026-12-01%3A" in seen[0][0]
    assert "k-test-0000" not in s.line()


def test_osf_versions_collapse_to_one_record(monkeypatch):
    d = lambda i, dt: dict(id=i, attributes=dict(title="Proof of the Collatz conjecture", date_created=dt, description="d", doi=None))
    feed(monkeypatch, {"api.osf.io": {"data": [d("e8x2w_v2", "2026-12-05T10:00:00"), d("e8x2w_v1", "2026-12-04T10:00:00")], "links": {"next": None}}})
    col, _ = run(fresh.run_osf)
    assert list(col.C) == ["osf:e8x2w"] and col.C["osf:e8x2w"]["url"].endswith("/e8x2w")


def test_figshare_title_must_carry_the_term(monkeypatch):
    rows = [dict(id=1, title="Fixed Structural Rhythm in Collatz Orbits", doi="10.6084/m9.figshare.1.v1", published_date="2026-12-18T13:42:50Z"),
            dict(id=2, title="Neuromyths in Education", doi="10.6084/m9.figshare.2.v1", published_date="2026-12-18T13:00:00Z")]
    monkeypatch.setattr(fresh, "_post", lambda src, u, body: (src.__setattr__("calls", src.calls + 1) or json.dumps(rows).encode(), ""))
    monkeypatch.setattr(fresh.time, "sleep", lambda s: None)
    col, s = run(fresh.run_figshare)
    assert list(col.C) == ["doi:10.6084/m9.figshare.1.v1"] and s.hits == 1


def zen(title, doi, date, creators=("Sato, T.",), related=(), concept=None, desc="Collatz Collatz conjecture"):
    return dict(doi=doi, conceptdoi=concept, metadata=dict(title=title, publication_date=date, description=desc, creators=[dict(name=c) for c in creators],
                related_identifiers=[dict(identifier=i, relation=r) for i, r in related]))


def test_zenodo_translation_linked_by_related_identifier_not_added():
    """The 18 Dec miss: a Japanese-title translation of a known English record, same day, slipped past the title-based dedupe."""
    k = fresh.Known(); k.add(doi="10.5281/zenodo.100", title="A Collatz result")
    col = fresh.Collector(k, 2025, "2026-12-01"); s = fresh.Src("zenodo")
    col.add(fresh.zenodo_cand(zen("コラッツ予想の結果", "10.5281/zenodo.101", "2026-12-18", related=[("10.5281/zenodo.100", "isVersionOf")])), s)
    assert not col.C and col.twins[0]["twin_of"] == "10.5281/zenodo.100"


def test_zenodo_translation_linked_by_concept_doi():
    k = fresh.Known(); k.add(doi="10.5281/zenodo.200", title="A Collatz result")
    col = fresh.Collector(k, 2025, "2026-12-01"); s = fresh.Src("zenodo")
    col.add(fresh.zenodo_cand(zen("コラッツ予想の結果", "10.5281/zenodo.201", "2026-12-18", concept="10.5281/zenodo.200")), s)
    assert not col.C and s.hits == 0


def test_zenodo_twins_in_one_batch_same_creator_day_other_script():
    col = fresh.Collector(fresh.Known(), 2025, "2026-12-01"); s = fresh.Src("zenodo")
    col.add(fresh.zenodo_cand(zen("On the Collatz conjecture", "10.5281/zenodo.300", "2026-12-18")), s)
    col.add(fresh.zenodo_cand(zen("コラッツ予想について", "10.5281/zenodo.301", "2026-12-18")), s)
    assert list(col.C) == ["doi:10.5281/zenodo.300"] and col.twins[0]["twin_of"] == "doi:10.5281/zenodo.300"


def test_same_author_same_day_two_english_papers_both_kept():
    col = fresh.Collector(fresh.Known(), 2025, "2026-12-01"); s = fresh.Src("zenodo")
    col.add(fresh.zenodo_cand(zen("Collatz paper one", "10.5281/zenodo.400", "2026-12-18")), s)
    col.add(fresh.zenodo_cand(zen("Collatz paper two", "10.5281/zenodo.401", "2026-12-18")), s)
    assert len(col.C) == 2 and not col.twins


def test_cjk_collatz_titles_are_relevant():
    assert fresh.relevant(dict(title="コラッツ予想の証明", abstract="", authors=[]))
    assert fresh.relevant(dict(title="考拉兹猜想", abstract="", authors=[]))


def test_main_sources_off_switch_and_skipped_keeps_last_ok(tmp_path, monkeypatch):
    calls = []
    monkeypatch.setitem(fresh.RUNNERS, "crossref", lambda col, s: calls.append("crossref"))
    monkeypatch.setitem(fresh.RUNNERS, "s2", lambda col, s: s.__setattr__("status", "skipped"))
    st = tmp_path / "st.json"
    assert fresh.main([str(tmp_path / "o.json"), "--sources", "crossref,s2", "--state", str(st), "--since", "2026-12-01"]) == 0
    got = json.loads(st.read_text())["sources"]
    assert calls == ["crossref"] and got["crossref"]["last_ok"] and got["s2"]["last_ok"]


def test_partial_run_advances_only_the_named_sources(tmp_path, monkeypatch):
    """`--sources crossref` used to move the global last_ok, so the sources not run lost their window."""
    monkeypatch.setitem(fresh.RUNNERS, "crossref", lambda col, s: None)
    st = tmp_path / "st.json"
    before = {"last_ok": "2026-12-01", "sources": {"arxiv": {"status": "ok", "last_ok": "2026-12-05"}}}
    st.write_text(json.dumps(before))
    fresh.main([str(tmp_path / "o.json"), "--sources", "crossref", "--state", str(st)])
    after = json.loads(st.read_text())
    assert after["last_ok"] == "2026-12-01" and after["sources"]["arxiv"] == before["sources"]["arxiv"]
    assert after["sources"]["crossref"]["last_ok"] > "2026-12-01"
    assert fresh.last_ok_of(after, ["crossref"]) == after["sources"]["crossref"]["last_ok"]
    assert fresh.last_ok_of(after, ["crossref", "arxiv"]) == "2026-12-05"


def test_full_run_advances_the_global_last_ok():
    srcs = [fresh.Src("arxiv"), fresh.Src("hal")]
    assert fresh.next_state({}, srcs, "2026-12-23", ["arxiv", "hal"])["last_ok"] == "2026-12-23"
    srcs[1].status = "timeout"
    st = fresh.next_state({}, srcs, "2026-12-23", ["arxiv", "hal"])
    assert "last_ok" not in st and "last_ok" not in st["sources"]["hal"]


def test_s2_key_reaches_fresh_through_the_lit_loader(monkeypatch, tmp_path):
    """#361: fresh.py's `_key` is the lit loader (env, then secrets.env, then principia.toml [lit]); a key there is used and never printed."""
    sec = tmp_path / "secrets.env"
    sec.write_text("export S2_API_KEY='k-from-secrets-env'\n")
    monkeypatch.delenv("S2_API_KEY", raising=False)
    monkeypatch.delenv("SEMANTIC_SCHOLAR_API_KEY", raising=False)
    monkeypatch.setenv("PRINCIPIA_SECRETS_ENV", str(sec))
    assert fresh._key("s2") == "k-from-secrets-env"
    seen = feed(monkeypatch, {"search/bulk": {"data": []}})
    col, s = run(fresh.run_s2)
    assert s.status != "skipped" and seen[0][1] == {"x-api-key": "k-from-secrets-env"}
    assert "k-from-secrets-env" not in s.line()


def test_s2_skip_line_says_where_the_key_was_looked_for(monkeypatch, tmp_path):
    monkeypatch.delenv("S2_API_KEY", raising=False)
    monkeypatch.delenv("SEMANTIC_SCHOLAR_API_KEY", raising=False)
    monkeypatch.setenv("PRINCIPIA_SECRETS_ENV", str(tmp_path / "none.env"))
    from principia import lit

    monkeypatch.setattr(lit, "_conf", lambda: {})
    col, s = run(fresh.run_s2)
    assert s.status == "skipped" and "secrets.env" in s.line() and "[lit] s2_key" in s.line()
    monkeypatch.setattr(fresh, "_key", lambda name: (fresh.LOADER_ERR.append("ImportError"), None)[1])
    col, s = run(fresh.run_s2)
    assert "loader unavailable (ImportError)" in s.line()
    fresh.LOADER_ERR.clear()


def test_a_hanging_source_hits_its_deadline_and_the_next_one_runs(tmp_path, monkeypatch, capsys):
    """#466: zbMATH hung the 20 Dec refresh; each source gets a wall-clock deadline."""
    real_get = fresh.get

    def slow_opener(req, timeout):
        time.sleep(30)
        raise OSError("timed out")

    monkeypatch.setattr(fresh, "get", lambda u, **kw: real_get(u, opener=slow_opener, **kw))
    ran = []
    monkeypatch.setitem(fresh.RUNNERS, "next", lambda col, src: ran.append(src.name))
    t0 = time.monotonic()
    fresh.main([str(tmp_path / "o.json"), "--sources", "zbmath,next", "--source-deadline", "0.3",
                "--state", str(tmp_path / "state.json"), "--no-record", "--since", "2026-12-01"])
    out = capsys.readouterr().out
    assert time.monotonic() - t0 < 10 and ran == ["next"]
    assert re.search(r"zbmath\s+budget\s+0 new hits in 1 calls \(stopped after 0.3 s", out)
    assert re.search(r"next\s+ok", out) and "INCOMPLETE" in out


def test_zenodo_software_linked_from_a_collatz_repo_readme_is_found(monkeypatch):
    """#576: Mangano's software record (title "Numlogic", no Collatz term in its metadata) was missed: not a resource
    type filter, the keyword queries cannot see it. A deposit named in a Collatz repo's README is looked up and kept."""
    rec = {"doi": "10.5281/zenodo.25330078", "conceptdoi": "10.5281/zenodo.25330077",
           "metadata": {"title": "Numlogic", "publication_date": "2026-12-17", "resource_type": {"type": "software"},
                        "creators": [{"name": "Mangano, Salvatore R."}],
                        "description": "<p>The relevant publication is https://github.com/smangano/numlogic/...</p>"}}
    seen = feed(monkeypatch, {"/api/records/25330078": rec, "/api/records/111": rec})
    k = fresh.Known(); k.add(doi="10.5281/zenodo.111")
    col = fresh.Collector(k, 2025, "2026-12-20"); s = fresh.Src("zenodo")
    fresh.run_zenodo_linked(col, s, links=[("111", "a/b"), ("25330078", "smangano/numlogic")], known=k)
    assert list(col.C) == ["doi:10.5281/zenodo.25330078"]
    assert col.C["doi:10.5281/zenodo.25330078"]["linked_from"] == "github:smangano/numlogic"
    assert [u for u, _ in seen] == ["https://zenodo.org/api/records/25330078"]  # the known deposit is not looked up
    assert not fresh.relevant({"title": "Numlogic", "abstract": ""})  # unlinked, it stays out


def test_ghdocs_zenodo_links_from_readmes(tmp_path):
    from principia import ghdocs
    d = tmp_path / "smangano" / "numlogic"
    (d / "files").mkdir(parents=True)
    (d / "manifest.json").write_text('{"repo": "smangano/numlogic", "pushed_at": "", "files": []}')
    (d / "files" / "README.md").write_text("[Zenodo](https://doi.org/10.5281/zenodo.25330078) and zenodo.org/records/25399583")
    assert ghdocs.zenodo_links(tmp_path) == [("25330078", "smangano/numlogic"), ("25399583", "smangano/numlogic")]


@pytest.mark.parametrize("code", [410, 404])
def test_a_deleted_zenodo_record_is_skipped_but_a_failing_search_fails(monkeypatch, capsys, code: int) -> None:
    """#618: one record Zenodo had deleted (410) marked the whole zenodo source failed."""
    import io
    import urllib.error

    real_get = fresh.get

    def opener(req, timeout):
        url = req.full_url
        if url.endswith("/records/2"):
            raise urllib.error.HTTPError(url, code, "GONE", None, None)
        if "?q=" in url:
            raise urllib.error.HTTPError(url, 500, "Server Error", None, None)
        rid = url.rsplit("/", 1)[1]
        rec = {"doi": f"10.5281/zenodo.{rid}", "metadata": {"title": f"T{rid}", "publication_date": "2026-12-17"}}
        return io.BytesIO(json.dumps(rec).encode())

    monkeypatch.setattr(fresh, "get", lambda u, **kw: real_get(u, opener=opener, sleep=lambda s: None, **kw))
    monkeypatch.setattr(fresh.PACER, "wait", lambda *a, **k: True)
    col, s = fresh.Collector(fresh.Known(), 2025, "2026-12-01"), fresh.Src("zenodo")
    links = [("1", "a/b"), ("2", "a/b"), ("2", "c/d"), ("3", "a/b")]
    fresh.run_zenodo_linked(col, s, links=links, known=fresh.Known())
    assert s.status == "ok" and not s.errs and s.calls == 3
    assert sorted(col.C) == ["doi:10.5281/zenodo.1", "doi:10.5281/zenodo.3"]
    assert capsys.readouterr().out.count("record 2: gone") == 1
    fresh.fetch(s, "https://zenodo.org/api/records?q=collatz")
    assert s.status == "error" and "500" in s.line()
