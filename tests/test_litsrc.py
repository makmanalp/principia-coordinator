"""Contract tests for principia/litsrc: every registered Source has metadata and a quirks docstring, returns a
SourceResult on success and on failure, reports a Status; records() for the local sources; dispatcher; seen hook."""
import json
import threading
import time
import urllib.error

import pytest

from principia import lit, litsrc
from principia.litsrc import base, dispatch, docs, local, seen

VALID = {"work": {"paper", "preprint", "manuscript", "thesis", "book", "webpage"},
         "statement": {"theorem", "lemma", "proposition", "definition", "conjecture", "problem", "remark", "section",
                       "sufficient-condition", "estimate", "family", "rated-step"},
         "formal": {"decl", "file", "package", "repo"}, "internal": {"note", "part", "ledger-decl"}}
NAMES = list(lit.SOURCES)


def test_registry_matches_lit_sources():
    assert litsrc.names() == NAMES


@pytest.mark.parametrize("name", NAMES)
def test_metadata_and_quirks(name):
    s = litsrc.get(name)
    assert s.name == name and s.kind in base.KINDS and s.in_all in base.IN_ALL
    assert s.holds and s.trust and s.record_kinds
    for rk in s.record_kinds:
        k, sub = rk.split("/")
        assert sub in VALID[k], rk
    assert "__doc__" in type(s).__dict__ and len(type(s).quirks()) > 40  # its own docstring, not the mixin's
    if s.key:
        assert s.key in lit.KEYS
    if s.host:
        assert s.host in lit.PACE, s.host
    m = s.meta()
    assert m["name"] == name and m["quirks"]


def _hit(name):
    return lit.hit(name, "A title long enough to dedupe", id="x1", doi="10.1/abc")


@pytest.mark.parametrize("name", NAMES)
def test_search_success_and_failure(name, monkeypatch):
    s = litsrc.get(name)
    monkeypatch.setattr(lit, "search", lambda src, q, n, o, r: [_hit(src)])
    r = s.search("q", 3)
    assert isinstance(r, base.SourceResult) and r.answered() and r.hits == 1 and r.items[0]["source"] == name
    assert r.elapsed is not None and r.code is None
    for exc, code in ((lit.Unavailable("no key configured", "no-key"), "no-key"), (RuntimeError("boom"), "other"),
                      (urllib.error.HTTPError("http://x", 429, "Too Many", {}, None), "rate-limited"),
                      (urllib.error.URLError("down"), "network")):
        def boom(*_a, e=exc):
            raise e
        monkeypatch.setattr(lit, "search", boom)
        r = s.search("q", 3)
        assert not r.answered() and r.code == code and r.reason and r.exc is exc and r.elapsed is not None
        assert set(r.to_dict()) == {"source", "hits", "code", "reason", "fix", "stale", "elapsed"}


def test_fetch_hits_goes_through_lit_sources(monkeypatch):
    monkeypatch.setitem(lit.SOURCES, "zbmath", lambda q, n, o: [_hit("zbmath")])
    monkeypatch.setattr(lit, "CACHE", lit.CACHE.parent / "nonexistent-cache-for-test")
    monkeypatch.setattr(lit, "cached", lambda src, q, p, fn, refresh=False: fn())
    assert litsrc.get("zbmath").search("q", 2).hits == 1


@pytest.mark.parametrize("name", NAMES)
def test_status(name, monkeypatch, tmp_path):
    monkeypatch.setattr(lit, "GH_RUN", lambda *a, **k: type("R", (), {"returncode": 0})())
    monkeypatch.setattr(lit, "CACHE", tmp_path)
    monkeypatch.setenv("PRINCIPIA_EXT_DIR", str(tmp_path))
    st = litsrc.get(name).status()
    assert isinstance(st, base.Status) and st.state in ("available", "stale", "missing")
    if st.state == "missing":
        assert st.reason


def test_live_sync_is_a_noop_and_records_not_implemented():
    s = litsrc.get("arxiv")
    r = s.sync()
    assert r.ok and r.skipped
    with pytest.raises(NotImplementedError):
        list(s.records())


# ---------------------------------------------------------------------- records() on small fixtures
def _check(recs):
    assert recs
    for r in recs:
        assert list(r) == list(base.CORE)
        assert r["subkind"] in VALID[r["kind"]]
        assert r["id"].startswith(r["source"] + ":")
    return recs


def test_records_aac_stacks(tmp_path, monkeypatch):
    a = tmp_path / "aac.jsonl"
    a.write_text("\n".join(json.dumps(c) for c in [
        {"id": "aac:statement:Abc", "kind": "statement", "name": "Abc", "statement": "abc", "fields": ["d"], "tags": ["abc"],
         "project": "p1", "links": {"page": "https://x"}, "uses": []},
        {"id": "aac:bridge:B", "kind": "bridge", "name": "B.lean", "statement": "bridge", "uses": ["Abc"], "links": {}},
        {"id": "aac:structure:S", "kind": "structure", "name": "S", "statement": "s", "uses": []}]))
    s = tmp_path / "stacks.jsonl"
    s.write_text(json.dumps({"tag": "000G", "type": "theorem", "name": "sets-theorem-x", "statement": "st", "chapter": "sets",
                             "lean": [["refl", "SetTheory.Refl", "C", "theorem", 3]], "status": "Core"}) + "\n")
    monkeypatch.setattr(lit, "AAC_CARDS", a)
    monkeypatch.setattr(lit, "STACKS_CARDS", s)
    ra = _check(list(litsrc.get("aac").records()))
    assert [(r["kind"], r["subkind"]) for r in ra] == [("statement", "theorem"), ("formal", "file"), ("formal", "decl")]
    assert {"rel": "bridges", "target": "aac:further:Abc"} in ra[1]["links"]
    rs = _check(list(litsrc.get("stacks").records()))
    assert rs[0]["local_only"] and rs[0]["links"] == [{"rel": "formalized_by", "target": "stacks:lean:refl"}]
    assert rs[1]["id"] == "stacks:lean:refl" and rs[1]["trust"] == "reviewed"


def test_records_cached_indexes(tmp_path, monkeypatch):
    monkeypatch.setattr(lit, "CACHE", tmp_path)
    (tmp_path / "_reservoir_index.json").write_text(json.dumps({"t": 0, "rows": [["o/p", "desc", ["nt"], 5]]}))
    (tmp_path / "_pa_index.json").write_text(json.dumps({"t": 0, "rows": [["https://proofatlas.ai/c/x", "x"]]}))
    monkeypatch.setattr(lit, "_pa_index_path", lambda: tmp_path / "_pa_index.json")
    monkeypatch.setattr(lit, "_ccc_index_path", lambda: tmp_path / "ccc.json")
    (tmp_path / "ccc.json").write_text(json.dumps({"t": 0, "rows": [
        {"key": "Tao2022", "title": "Almost all", "authors": ["Tao"], "year": 2022, "status": "audit",
         "doi": "https://doi.org/10.1/x", "arxiv": "https://arxiv.org/abs/1909.03562", "url": None}]}))
    monkeypatch.setattr(lit, "sc_load", lambda: {"records": {"s": {"slug": "s", "title": "T", "verdict": "solved"}}})
    monkeypatch.setattr(lit, "md_load", lambda: {"records": {"m": {"slug": "m", "title": "M", "repo": "https://g",
                                                                   "palomar_id": "PALOMAR-2026-01-01-1"}}})
    assert _check(list(litsrc.get("reservoir").records()))[0]["extra"]["stars"] == 5
    assert _check(list(litsrc.get("pa").records()))[0]["url"].endswith("/c/x")
    c = _check(list(litsrc.get("ccc").records()))[0]
    assert {"rel": "same_as", "target": "arxiv:1909.03562"} in c["links"] and c["date"] == "2022"
    assert _check(list(litsrc.get("sc").records()))[0]["status"] == "claimed"
    assert len(_check(list(litsrc.get("md").records()))[0]["links"]) == 2


def test_records_corpus(tmp_path, monkeypatch):
    ip = tmp_path / "INDEX.jsonl"
    ip.write_text(json.dumps({"key": "K1", "citation": "A (1976) T", "year": 1976, "refereed": "y",
                              "ids": {"doi": "10.1/t"}, "abstract": "ab",
                              "statements": [{"kind": "Lemma", "num": "2", "text": "x"}]}) + "\n")
    monkeypatch.setenv("PRINCIPIA_CORPUS_INDEX", str(ip))
    rs = _check(list(litsrc.get("corpus").records()))
    assert rs[0]["subkind"] == "paper" and rs[0]["url"] == "https://doi.org/10.1/t"
    assert rs[1]["kind"] == "statement" and rs[1]["subkind"] == "lemma" and rs[1]["local_only"]
    assert "first_seen" not in rs[0]["extra"]
    (tmp_path / "added.tsv").write_text("doi:10.1/T\t2026-12-20\n10.1/t\t2026-12-18\n")
    assert next(iter(litsrc.get("corpus").records()))["extra"]["first_seen"] == "2026-12-18"


def test_records_missing_data_yields_nothing(tmp_path, monkeypatch):
    monkeypatch.setattr(lit, "CACHE", tmp_path)
    monkeypatch.setenv("PRINCIPIA_EXT_DIR", str(tmp_path))
    monkeypatch.setattr(lit, "sc_load", lambda: None)
    monkeypatch.setattr(lit, "md_load", lambda: None)
    for n in ("fc", "oam", "reservoir", "ccc", "sc", "md"):
        assert list(litsrc.get(n).records()) == []
    assert local._rows(tmp_path / "nope.json") is None


# ---------------------------------------------------------------------- dispatcher
def test_run_many_parallel_ordered_with_timeout(monkeypatch):
    def fake(src, q, n, o, r):
        time.sleep({"arxiv": 0.3, "zbmath": 0.3, "mo": 1.5}[src])
        return [_hit(src)]
    monkeypatch.setattr(lit, "search", fake)
    t0 = time.monotonic()
    res = dispatch.run_many(["mo", "zbmath", "arxiv"], "q", 3, deadline=0.8)
    assert time.monotonic() - t0 < 1.5
    assert [r.source for r in res] == ["mo", "zbmath", "arxiv"]
    assert res[0].code == "timeout" and res[0].reason == "timeout after 0.8 s"
    assert res[1].hits == res[2].hits == 1


def test_pace_lock_serialises_threads(monkeypatch, tmp_path):
    monkeypatch.setattr(lit, "CACHE", tmp_path)
    monkeypatch.setitem(lit.PACE, "testhost", 0.2)
    monkeypatch.setattr(lit, "SLEEP", time.sleep)
    stamps = []

    def go():
        lit._pace("testhost")
        stamps.append(time.monotonic())
    ts = [threading.Thread(target=go) for _ in range(3)]
    for t in ts:
        t.start()
    for t in ts:
        t.join()
    stamps.sort()
    assert stamps[2] - stamps[0] >= 0.35


# ---------------------------------------------------------------------- seen.jsonl (#257)
def test_seen_hook_appends_new_papers_once(monkeypatch, tmp_path):
    p = tmp_path / "seen.jsonl"
    monkeypatch.setenv("PRINCIPIA_SEEN", str(p))
    seen._KNOWN[0] = None
    monkeypatch.setattr(lit, "search", lambda src, q, n, o, r: [_hit(src), lit.hit(src, "Another rather long title", arxiv="2101.00001")])
    litsrc.get("arxiv").search("collatz", 3)
    litsrc.get("zbmath").search("collatz", 3)  # same papers: nothing new
    litsrc.get("stacks").search("collatz", 3)  # not a paper source
    rows = [json.loads(x) for x in p.read_text().splitlines()]
    assert [(r["source"], r["query"]) for r in rows] == [("arxiv", "collatz")] * 2
    assert rows[0]["doi"] == "10.1/abc"
    monkeypatch.setenv("PRINCIPIA_SEEN", "0")
    assert seen.path() is None


def test_seen_file_of_a_worktree_is_the_data_roots(monkeypatch, tmp_path):
    """#614: seen.jsonl was written under the checkout, so a worktree's live finds were deleted with the worktree."""
    monkeypatch.delenv("PRINCIPIA_SEEN", raising=False)
    monkeypatch.setenv("PRINCIPIA_DATA_ROOT", str(tmp_path / "main"))
    assert seen.path() == str(tmp_path / "main" / "work" / "corpus" / "seen.jsonl")


def test_failing_result_hook_is_reported_once_and_never_fails_the_search(monkeypatch, capsys):
    """#608: a hook that raises used to vanish (except: pass); now one stderr line per hook and error type."""
    def broken(src, q, opts, result):
        raise RuntimeError("disk full")
    monkeypatch.setattr(base, "RESULT_HOOKS", [broken])
    monkeypatch.setattr(base, "_HOOK_WARNED", set())
    monkeypatch.setattr(lit, "search", lambda src, q, n, o, r: [_hit(src)])
    assert litsrc.get("zbmath").search("q", 2).hits == 1
    assert litsrc.get("zbmath").search("q2", 2).hits == 1
    err = capsys.readouterr().err
    assert err.count("result hook") == 1 and "RuntimeError: disk full" in err


# ---------------------------------------------------------------------- docs
def test_docs_table_matches_lit_search_md():
    t = docs.table()
    assert t.count("\n") == len(NAMES) + 1
    txt = (docs.paths.ROOT / "docs" / "LIT-SEARCH.md").read_text(encoding="utf-8")
    i, j = txt.index(docs.BEGIN), txt.index(docs.END)
    assert txt[i + len(docs.BEGIN):j].strip() == t, "run: ./p lit sources --md --write"
