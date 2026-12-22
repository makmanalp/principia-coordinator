"""principia/fringe.py (#260): the corpus fringe tier. Tier field, admission rule, never expanded, ranking penalty,
tier operators, and fringe never reaching public outputs. No network."""

from __future__ import annotations

import hashlib
import importlib.util
import json
import os
import sqlite3
from pathlib import Path
from typing import Any

import pytest

from principia import fringe as F
from principia.litkit import qparse
from principia import unified as U
from principia import unified_export as X
from principia.litsrc.base import record

TERMS = F.load_terms()


@pytest.fixture(autouse=True)
def _own_lit_cache(tmp_path, monkeypatch):
    monkeypatch.setenv(
        "PRINCIPIA_LIT_CACHE", str(tmp_path / "lit_cache")
    )  # never the real lit cache


CORE_REL = F._core_rx()


def meta(oa: str, title: str, abstract: str = "", cited: int = 0) -> dict[str, Any]:
    return {
        "oa": oa,
        "title": title,
        "abstract": abstract,
        "year": 1990,
        "authors": ["A. Baker"],
        "venue": "Mathematika",
        "cited": cited,
    }


def oa_raw(
    wid: str, title: str, refs: tuple[str, ...] = (), cited: int = 1
) -> dict[str, Any]:
    return {
        "id": "https://openalex.org/" + wid,
        "title": title,
        "publication_year": 2000,
        "referenced_works": ["https://openalex.org/" + r for r in refs],
        "cited_by_count": cited,
    }


# ------------------------------------------------------------------ tier field
def test_tier_is_said_once_and_rows_are_metadata_only():
    assert F.TIERS == ("core", "fringe")
    row = F.fringe_row(
        meta("W9", "Linear forms in logarithms") | {"pdf": "x.pdf", "refs": ["W1"]},
        ["W2", "W1", "W1"],
        "cited-by-core",
        "2026-12-20",
    )
    assert (
        row["tier"] == "fringe"
        and row["fringe_of"] == ["W1", "W2"]
        and row["fringe_reason"] == "cited-by-core"
    )
    assert "pdf" not in row and "refs" not in row  # no PDF, no expansion state
    assert (
        F.tier_of(row) == "fringe"
        and F.tier_of({"source": "corpus"}) == "core"
        and F.tier_of({"source": "fringe"}) == "fringe"
    )
    assert "author-catalogue" in F.REASONS  # the hook exists (not built)
    with pytest.raises(AssertionError):
        F.fringe_row(meta("W9", "x"), [], "because", "2026-12-20")


def test_records_are_public_and_tagged(tmp_path):
    p = tmp_path / "fringe.jsonl"
    F.save_store(
        {
            "W9": F.fringe_row(
                meta("W9", "Linear forms in logarithms") | {"doi": "10.1/x"},
                ["W1", "W2"],
                "cited-by-core",
                "d",
            )
        },
        p,
    )
    (r,) = list(F.records(p))
    assert (
        r["id"] == "fringe:W9" and r["source"] == "fringe" and r["local_only"] is False
    )
    assert r["extra"]["tier"] == "fringe" and r["extra"]["fringe_of"] == ["W1", "W2"]
    assert r["url"] == "https://doi.org/10.1/x"


def test_merge_unions_links_and_counts_new():
    st: dict[str, Any] = {}
    assert (
        F.merge(st, [F.fringe_row(meta("W9", "t"), ["W1"], "cited-by-core", "d")]) == 1
    )
    assert F.merge(st, [F.fringe_row(meta("W9", "t"), ["W2"], "cites-core", "d")]) == 0
    assert (
        st["W9"]["fringe_of"] == ["W1", "W2"]
        and st["W9"]["fringe_reason"] == "cited-by-core"
    )


# ------------------------------------------------------------------ admission rule
def test_core_rule_needs_two_links_and_a_term():
    c = {
        "W1": {
            "meta": meta("W1", "Linear forms in the logarithms of algebraic numbers"),
            "links": {"a": "cited-by", "b": "cited-by"},
        },
        "W2": {
            "meta": meta(
                "W2", "Linear forms in the logarithms of algebraic numbers II"
            ),
            "links": {"a": "cited-by"},
        },  # 1 link
        "W3": {
            "meta": meta("W3", "Hail growth in a multicell storm"),
            "links": {"a": "cited-by", "b": "cites"},
        },  # no term
        "W4": {
            "meta": meta("W4", "The 3x+1 problem and 2-adic dynamics"),
            "links": {"a": "cites", "b": "cites"},
        },  # core filter
        "W5": {"meta": None, "links": {"a": "cites", "b": "cites"}},
    }
    ok, n = F.admit(c, TERMS, CORE_REL, "core")
    assert [k for k, _ in ok] == ["W1"]
    assert (
        n["links"],
        n["terms"],
        n["core_filter"],
        n["no_metadata"],
        n["admitted"],
    ) == (1, 1, 1, 1, 1)
    assert (
        F.reason_of(c["W1"], "core") == "cited-by-core"
        and F.reason_of(c["W4"], "core") == "cites-core"
    )


def test_seed_rule_is_links_or_term_and_capped_best_first():
    c = {
        "W1": {
            "meta": meta("W1", "Something unrelated", cited=5),
            "links": {"s1": "cites", "s2": "cites"},
        },  # 2 links
        "W2": {
            "meta": meta("W2", "Matrix rigidity of Vandermonde matrices", cited=50),
            "links": {"s1": "cites"},
        },  # a term
        "W3": {
            "meta": meta("W3", "Something unrelated", cited=99),
            "links": {"s1": "cites"},
        },  # neither
    }
    ok, n = F.admit(c, TERMS, CORE_REL, "seed", cap=1)
    assert [k for k, _ in ok] == ["W1"] and n["capped"] == 1 and n["relevance"] == 1


def test_core_candidates_use_stored_refs_and_the_pool_never_fringe_nodes():
    nodes = {
        "Wa": {"refs": ["Wx", "Wb", "Wk"]},
        "Wb": {"refs": ["Wx", "Wy"]},
        "Wf": {
            "refs": ["Wy", "Wz"],
            "tier": "fringe",
        },  # a fringe node is not a core paper: its refs link nothing
    }
    pool = [
        {
            "oa": "Wy",
            "core": "Wa",
            "dir": "cites",
            "meta": meta("Wy", "Baker's theorem"),
        },
        {"oa": "Wq", "core": "Wf", "dir": "cites"},
    ]
    c = F.core_candidates(nodes, pool, known={"Wk"})
    assert set(c) == {"Wx", "Wy"}
    assert c["Wx"]["links"] == {"Wa": "cited-by", "Wb": "cited-by"}
    assert (
        c["Wy"]["links"] == {"Wb": "cited-by", "Wa": "cites"}
        and c["Wy"]["meta"]["title"] == "Baker's theorem"
    )


def test_fringe_nodes_are_never_expanded_by_the_snowball(tmp_path):
    spec = importlib.util.spec_from_file_location(
        "snow_new_t", F.paths.ROOT / "work" / "corpus" / "snow_new.py"
    )
    assert spec and spec.loader
    sn = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(sn)
    nodes = {"W1": {"doi": "10.1/a"}, "W2": {"doi": "10.1/b", "tier": "fringe"}}
    added = {"10.1/a": "2026-12-20", "10.1/b": "2026-12-20"}
    assert sn.new_candidates(nodes, set(), added, "2026-12-01") == ["W1"]
    src = (F.paths.ROOT / "work" / "corpus" / "snow.py").read_text()
    assert (
        src.count("core_nodes()") >= 3
    )  # every hop mode picks candidates from core nodes only


def test_terms_live_in_a_data_file():
    assert F.TERMS_FILE.is_file() and F.matches(
        {"title": "Hankel determinants of the Thue-Morse sequence"}, TERMS
    )
    assert not F.matches({"title": "Hail growth in an Oklahoma multicell storm"}, TERMS)


# ------------------------------------------------------------------ seed fringe (fake OpenAlex)
def test_seed_fringe_one_hop_with_fake_openalex(tmp_path):
    cdir = tmp_path / "work" / "corpus"
    cdir.mkdir(parents=True)
    (cdir / "snow.json").write_text(
        json.dumps({"nodes": {"Wcore": {"refs": []}}, "edges": []})
    )
    works = {
        "W1": oa_raw("W1", "Seed one on matrix rigidity", refs=("W10", "W11", "Wcore")),
        "W2": oa_raw("W2", "Seed two", refs=("W10",)),
        "W10": oa_raw("W10", "A shared reference", cited=7),
        "W11": oa_raw("W11", "Unrelated cooking paper"),
        "W20": oa_raw("W20", "Hankel determinants and rigidity", cited=3),
    }
    calls: list[str] = []

    def get(url: str) -> dict[str, Any] | None:
        calls.append(url)
        if "cites%3AW1" in url:
            return {"results": [works["W20"]]}
        if "cites%3A" in url:
            return {"results": []}
        if "openalex_id" in url:
            ids = url.split("openalex_id%3A")[1].split("&")[0].split("%7C")
            return {"results": [works[i] for i in ids if i in works]}
        return None

    rows, n = F.seed_fringe(["W1", "W2"], cdir, get, TERMS, None, known=set())
    got = {r["oa"]: r for r in rows}
    assert set(got) == {
        "W10",
        "W20",
    }  # W10: 2 seed links; W20: a term; W11: neither; Wcore: already core
    assert (
        got["W10"]["fringe_of"] == ["W1", "W2"]
        and got["W10"]["fringe_reason"] == "seed-neighbour"
    )
    assert n["resolved"] == 2 and n["relevance"] == 1
    assert all("mailto" not in u and "@" not in u for u in calls)


def test_cache_is_used_offline(tmp_path):
    url = F.OA + "filter=openalex_id%3AW1"
    (tmp_path / (hashlib.sha1(url.encode()).hexdigest() + ".json")).write_text(
        json.dumps({"results": [1]})
    )
    get = F.cached_get(tmp_path, offline=True)
    assert get(url) == {"results": [1]} and get(url + "x") is None


def test_work_cache_serves_a_different_batch_offline(tmp_path):
    """Regression (20 Dec): the cache was keyed by batch URL, so the refresh dry-run (a different candidate set) missed it."""
    calls: list[str] = []

    def online(url: str) -> dict[str, Any]:
        calls.append(url)
        return {"results": [oa_raw("W1", "One"), oa_raw("W2", "Two")]}

    assert set(F.fetch_works(["W1", "W2"], online)) == {"W1", "W2"}
    got = F.fetch_works(["W2"], F.cached_get(tmp_path / "none", offline=True))
    assert got["W2"]["title"] == "Two" and len(calls) == 1


# ------------------------------------------------------------------ search: penalty, operators, display
def _paper(src: str, nid: str, title: str, text: str) -> dict[str, Any]:
    return record(
        src,
        nid,
        "work",
        "paper",
        trust="refereed",
        title=title,
        text=text,
        date="1990",
        local_only=src == "fringe",
        extra={
            "tier": "fringe",
            "fringe_of": ["W1", "W2"],
            "fringe_reason": "cited-by-core",
        }
        if src == "fringe"
        else {},
    )


@pytest.fixture
def ix(tmp_path, monkeypatch):
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(tmp_path / "u.sqlite"))
    b = U.Builder(tmp_path / "u.sqlite", log=lambda m: None)
    body = "cycles of the map bounded by linear forms in logarithms"
    for r in (
        _paper("corpus", "W1", "Bounds on cycles via linear forms in logarithms", body),
        _paper("fringe", "W9", "Bounds on cycles via linear forms in logarithms", body),
        _paper("corpus", "W3", "Stopping times", "density of stopping times"),
    ):
        b.insert(r)
    b.regroup()
    b.close()
    i = U.Index(tmp_path / "u.sqlite")
    yield i
    i.close()


def test_fringe_ranks_below_an_equal_core_record(ix):
    hits = ix.search("cycles linear forms in logarithms", 5, collapse=False)
    ids = [h["id"] for h in hits]
    assert ids.index("corpus:W1") < ids.index("fringe:W9")
    f, c = hits[ids.index("fringe:W9")], hits[ids.index("corpus:W1")]
    assert f["score"] == pytest.approx(c["score"] * U.FRINGE_W, rel=1e-6)


@pytest.mark.parametrize(
    "q,want",
    [
        ("cycles logarithms tier:fringe", {"fringe:W9"}),
        ("cycles logarithms tier:core", {"corpus:W1"}),
        ("cycles logarithms -tier:fringe", {"corpus:W1"}),
    ],
)
def test_tier_operators(ix, q, want):
    text, f = qparse.split(q)
    assert {h["id"] for h in ix.search(text, 5, f, collapse=False)} == want


def test_tier_operator_parse():
    assert qparse.split("rigidity tier:fringe") == ("rigidity", {"tier": "fringe"})
    assert qparse.split("rigidity -tier:fringe")[1] == {"not_tier": "fringe"}


def test_fringe_hit_shows_tag_and_links(ix):
    (h,) = ix.search(
        "cycles logarithms tier:fringe".replace(" tier:fringe", ""),
        5,
        {"tier": "fringe"},
    )
    assert h["tier"] == "fringe" and h["fringe_of"] == ["W1", "W2"]
    assert "~ fringe (cited-by-core; of W1, W2)" in U.fmt_hit(h)


def test_core_only_unchanged_without_fringe_records(tmp_path, monkeypatch):
    monkeypatch.setenv("PRINCIPIA_CORPUS_FRINGE", str(tmp_path / "none.jsonl"))
    assert list(F.records()) == []
    b = U.Builder(tmp_path / "u.sqlite", log=lambda m: None)
    assert b.sync_source("fringe")["records"] == 0
    b.close()


# ------------------------------------------------------------------ public (20 Dec): what the snapshot ships, and nothing more
WF = "W2000000009"  # a real-shaped OpenAlex id, so the record gets its cid
TOP_OK = {"id", "cid", "source", "kind", "subkind", "trust", "status", "title", "text", "url", "date", "authors", "links", "ids", "signals", "quality", "extra"}


def _export_lines(path: Path) -> list[str]:
    return [X.line_of(r) for r in X.iter_public(path)]


def _store(tmp_path: Path, monkeypatch) -> Path:
    store = tmp_path / "fringe.jsonl"
    F.save_store(
        {WF: F.fringe_row(meta(WF, "Linear forms in logarithms", "an abstract about linear forms", cited=7) | {"doi": "10.1/lf", "type": "article"}, ["W1", "W2"], "cited-by-core", "2026-12-20")},
        store,
    )
    # the pool of rejected hop records next to it: never read by the export
    (tmp_path / "fringe_pool.jsonl").write_text(json.dumps({"oa": "W2000000077", "title": "POOLONLY rejected record"}) + "\n")
    monkeypatch.setenv("PRINCIPIA_CORPUS_FRINGE", str(store))
    return store


def _build(path: Path, with_fringe: bool, extra_recs: tuple = ()) -> None:
    b = U.Builder(path, log=lambda m: None)
    b.insert(_paper("corpus", "W1", "Bounds on cycles via linear forms in logarithms", "abstract"))
    for r in extra_recs:
        b.insert(r)
    if with_fringe:
        assert b.sync_source("fringe")["records"] == 1
    b.regroup()
    b.close()


def test_fringe_records_are_exported_with_exactly_the_whitelisted_fields(tmp_path, monkeypatch):
    _store(tmp_path, monkeypatch)
    _build(tmp_path / "u.sqlite", True)
    recs = {r["id"]: r for r in X.iter_public(tmp_path / "u.sqlite")}
    f = recs[f"fringe:{WF}"]
    assert f["source"] == "fringe" and f["cid"] == f"openalex:{WF}" and f["kind"] == "work"
    assert set(f) <= TOP_OK
    assert f["text"] == "an abstract about linear forms"  # the OpenAlex abstract ships, like corpus abstracts
    assert f["extra"] == {"tier": "fringe", "fringe_of": ["W1", "W2"], "fringe_reason": "cited-by-core", "doi": "10.1/lf", "openalex": WF, "cited_by_count": 7}
    assert set(f["extra"]) <= X.FRINGE_EXTRA
    assert not X.validate(f, X.record_schema())
    blob = "".join(_export_lines(tmp_path / "u.sqlite"))
    assert "POOLONLY" not in blob and "venue" not in blob and "Mathematika" not in blob and "added" not in blob
    assert "tier" not in json.dumps(recs["corpus:W1"])  # core records carry no tier keys


def test_fringe_non_whitelisted_keys_never_leave(tmp_path, monkeypatch):
    junk = record("fringe", "W2000000010", "work", "paper", title="T", text="abs",
                  extra={"tier": "fringe", "fringe_of": ["W1"], "fringe_reason": "cites-core", "library_key": "x", "hop": 2, "has_fulltext": True})
    stmt = record("fringe", "W2000000011#2", "statement", "theorem", title="S", text="statement text", extra={"tier": "fringe"})
    core = record("corpus", "W2000000012", "work", "paper", title="C", extra={"tier": "fringe", "fringe_of": ["W1"], "doi": "10.1/c"})
    monkeypatch.setenv("PRINCIPIA_CORPUS_FRINGE", str(tmp_path / "none.jsonl"))
    _build(tmp_path / "u.sqlite", False, (junk, stmt, core))
    recs = {r["id"]: r for r in X.iter_public(tmp_path / "u.sqlite")}
    assert recs["fringe:W2000000010"]["extra"] == {"tier": "fringe", "fringe_of": ["W1"], "fringe_reason": "cites-core"}
    assert "fringe:W2000000011#2" not in recs  # only paper records
    assert recs["corpus:W2000000012"]["extra"] == {"doi": "10.1/c"}  # tier keys only on fringe records


def test_core_only_export_is_byte_identical_without_fringe_records(tmp_path, monkeypatch):
    monkeypatch.setenv("PRINCIPIA_CORPUS_FRINGE", str(tmp_path / "none.jsonl"))
    a, b2 = tmp_path / "a.sqlite", tmp_path / "b.sqlite"
    _build(a, False)
    bb = U.Builder(b2, log=lambda m: None)
    bb.insert(_paper("corpus", "W1", "Bounds on cycles via linear forms in logarithms", "abstract"))
    assert bb.sync_source("fringe")["records"] == 0
    bb.regroup()
    bb.close()
    la, lb = _export_lines(a), _export_lines(b2)
    assert la and hashlib.sha256("".join(la).encode()).hexdigest() == hashlib.sha256("".join(lb).encode()).hexdigest()


def _gz(tmp_path: Path, *recs: dict) -> Path:
    import gzip

    p = tmp_path / "s.jsonl.gz"
    with gzip.open(p, "wt") as f:
        for r in recs:
            f.write(json.dumps(r) + "\n")
    return p


def test_scan_passes_fringe_rows_and_refuses_anything_outside_the_whitelist(tmp_path):
    ok = {"id": f"fringe:{WF}", "source": "fringe", "kind": "work", "text": "abstract", "extra": {"tier": "fringe", "fringe_of": ["W1"], "fringe_reason": "cited-by-core", "openalex": WF}}
    assert X.scan(_gz(tmp_path, ok)) == []
    for bad in (
        dict(ok, extra=dict(ok["extra"], hop=1)),            # extra key outside FRINGE_EXTRA (though EXTRA_OK has it)
        dict(ok, extra={k: v for k, v in ok["extra"].items() if k != "tier"}),  # no tier
        dict(ok, kind="statement"),
        {"id": "corpus:W1", "source": "corpus", "kind": "work", "extra": {"tier": "fringe"}},  # tier keys on core
        dict(ok, body="full text"),
    ):
        assert X.scan(_gz(tmp_path, bad)), bad


def test_export_manifest_counts_and_licences_fringe(tmp_path, monkeypatch):
    _store(tmp_path, monkeypatch)
    _build(tmp_path / "u.sqlite", True)
    monkeypatch.setenv("PRINCIPIA_SNAPSHOT_DIR", str(tmp_path / "cache"))
    man = X.export(tmp_path / "rel" / X.BLOB, tmp_path / "u.sqlite", log=lambda m: None)  # runs scan() and the schema
    assert man["sources"]["fringe"]["records"] == 1 and "OpenAlex" in man["sources"]["fringe"]["licence"]
    assert "fringe" in man["policy"]


def test_snapshot_client_gets_the_same_fringe_behaviour(tmp_path, monkeypatch):
    """A clone that only has the snapshot: tag, FRINGE_W penalty and the tier operators work as on the local index."""
    _store(tmp_path, monkeypatch)
    src = tmp_path / "u.sqlite"
    b = U.Builder(src, log=lambda m: None)
    body = "cycles of the map bounded by linear forms in logarithms"
    b.insert(_paper("corpus", "W2000000001", "Bounds on cycles via linear forms in logarithms", body))
    b.insert(record("fringe", "W2000000002", "work", "paper", trust="refereed", title="Bounds on cycles via linear forms in logarithms",
                    text=body, date="1990", extra={"tier": "fringe", "fringe_of": ["W1", "W2"], "fringe_reason": "cited-by-core"}))
    b.regroup()
    b.close()
    monkeypatch.setenv("PRINCIPIA_SNAPSHOT_DIR", str(tmp_path / "cache"))
    blob = tmp_path / "rel" / X.BLOB
    man = X.export(blob, src, log=lambda m: None)
    cli = tmp_path / "client.sqlite"
    X.import_snapshot(blob, cli, man, log=lambda m: None)
    ix = U.Index(cli)
    try:
        hits = ix.search("cycles linear forms in logarithms", 5, collapse=False)
        ids = [h["id"] for h in hits]
        c, f = hits[ids.index("corpus:W2000000001")], hits[ids.index("fringe:W2000000002")]
        assert ids.index(c["id"]) < ids.index(f["id"])
        assert f["score"] == pytest.approx(c["score"] * U.FRINGE_W, rel=1e-6)
        assert f["tier"] == "fringe" and "~ fringe (cited-by-core; of W1, W2)" in U.fmt_hit(f)
        for q, want in (("cycles logarithms tier:fringe", {"fringe:W2000000002"}), ("cycles logarithms tier:core", {"corpus:W2000000001"}),
                        ("cycles logarithms -tier:fringe", {"corpus:W2000000001"})):
            text, flt = qparse.split(q)
            assert {h["id"] for h in ix.search(text, 5, flt, collapse=False)} == want, q
    finally:
        ix.close()


def test_schema_fringe_reasons_match_the_code():
    sch = X.record_schema()
    assert sch["properties"]["extra"]["properties"]["fringe_reason"]["enum"] == list(F.REASONS)
    assert "fringe" in sch["properties"]["source"]["enum"]


def test_hf_card_has_the_fringe_config_paragraph(tmp_path, monkeypatch):
    from principia import unified_hf as H

    _store(tmp_path, monkeypatch)
    _build(tmp_path / "u.sqlite", True)
    got = H.export_hf(tmp_path / "hf", index=tmp_path / "u.sqlite", log=lambda m: None)
    assert got["fringe"] == 1
    card = (tmp_path / "hf" / "README.md").read_text()
    assert "config_name: fringe" in card and "**`fringe`**: Papers one citation hop" in card


def test_fringe_files_are_gitignored_and_pubsync_excluded():
    root = F.paths.ROOT
    gi = (root / ".gitignore").read_text()
    ps = (root / "tools" / "pubsync.sh").read_text()
    for n in ("work/corpus/fringe.jsonl", "work/corpus/fringe_pool.jsonl"):
        assert n in gi and f"--exclude '{n}'" in ps


def test_build_public_reads_only_the_core_index():
    src = (F.paths.ROOT / "work" / "corpus" / "build_public.py").read_text()
    assert (
        "fringe" not in src
    )  # index_public.jsonl / papers.tsv come from INDEX.jsonl, which never holds fringe records


# ------------------------------------------------------------------ retag (staged, reversible) and the refresh hook
def _rec(key: str, **kw: Any) -> dict[str, Any]:
    return {
        "key": key,
        "citation": f"A (2020) Title {key}",
        "year": 2020,
        "ids": {},
        "hop": 4,
        "abstract": "x",
        "statements": [],
        **kw,
    }


def fake_run(calls: list[str]):
    def run(cmd, cwd, timeout=0):
        name = (
            os.path.basename(cmd[2])
            if str(cmd[2]).endswith(".py")
            else os.path.basename(cmd[0])
        )
        calls.append(name)
        cor = Path(cwd) / "work" / "corpus"
        if name == "build_public.py":
            rows = [
                json.loads(x)
                for x in (cor / "INDEX.jsonl").read_text().splitlines()
                if x.strip()
            ]
            (cor / "papers.tsv").write_text("".join(r["key"] + "\n" for r in rows))
            (cor / "index_public.jsonl").write_text(
                "".join(json.dumps({"key": r["key"]}) + "\n" for r in rows)
            )
        return 0, "ok"

    return run


@pytest.fixture
def root(tmp_path):
    c = tmp_path / "work" / "corpus"
    c.mkdir(parents=True)
    nodes = {
        "W1": {"oa": "W1", "title": "Collatz paper", "hop": 1, "refs": []},
        "W2": {
            "oa": "W2",
            "title": "Hankel determinants",
            "arxiv": "1503.02797",
            "hop": 4,
            "refs": [],
        },
    }
    (c / "snow.json").write_text(
        json.dumps({"nodes": nodes, "edges": [["W1", "W2", "cites"]], "done": []})
    )
    (c / "INDEX.jsonl").write_text(
        json.dumps(_rec("W1"))
        + "\n"
        + json.dumps(_rec("W2", ids={"arxiv": "1503.02797", "oa": "W2"}))
        + "\n"
    )
    (c / "graph.tsv").write_text("from\tto\trelation\nW1\tW2\tcites\n")
    (c / "papers.tsv").write_text("W1\nW2\n")
    (c / "index_public.jsonl").write_text('{"key": "W1"}\n{"key": "W2"}\n')
    return tmp_path


def test_retag_moves_a_core_record_out_of_public_and_untag_restores_it(root):
    c = root / "work" / "corpus"
    before = {n: (c / n).read_text() for n in ("INDEX.jsonl", "snow.json")}
    calls: list[str] = []
    s = F.retag(root, ["arXiv:1503.02797"], dry_run=True)
    assert s["moved"] == ["W2"] and not (c / "fringe.jsonl").exists()
    s = F.retag(root, ["1503.02797"], run=fake_run(calls), build=False)
    assert s["moved"] == ["W2"] and calls == ["build_public.py"]
    st = F.load_store(c / "fringe.jsonl")
    assert st["W2"]["fringe_reason"] == "retagged" and st["W2"]["fringe_of"] == ["W1"]
    assert (
        "W2" not in (c / "index_public.jsonl").read_text()
        and "W2" not in (c / "papers.tsv").read_text()
    )
    assert (
        "W2" not in json.loads((c / "snow.json").read_text())["nodes"]
    )  # out of the snowball: never expanded
    s = F.retag(root, ["1503.02797"], untag=True, run=fake_run(calls), build=False)
    assert s["moved"] == ["W2"] and F.load_store(c / "fringe.jsonl") == {}
    assert json.loads((c / "snow.json").read_text()) == json.loads(before["snow.json"])

    def recs(t: str) -> list[dict[str, Any]]:
        return sorted(
            (json.loads(x) for x in t.splitlines() if x.strip()), key=lambda r: r["key"]
        )

    assert recs((c / "INDEX.jsonl").read_text()) == recs(before["INDEX.jsonl"])


def test_seeds_file_lists_the_27_hand_seeded_papers():
    seeds = F.read_seeds(F.SEEDS_FILE)
    assert len(seeds) == 27 and "1503.02797" in seeds


def test_refresh_fringe_step_is_off_by_default():
    import inspect

    from principia import corpus_refresh as cr

    assert inspect.signature(cr.refresh).parameters["fringe"].default is False
    assert (
        cr.DATA["fringe.jsonl"] == "fringe"
    )  # installed only when the fringe step ran and succeeded


def test_refresh_fringe_step_writes_staged_store(root):
    c = root / "work" / "corpus"
    nodes = {"Wa": {"refs": ["W7"]}, "Wb": {"refs": ["W7"]}}
    (c / "snow.json").write_text(json.dumps({"nodes": nodes, "edges": []}))

    def get(url: str) -> dict[str, Any]:
        return {
            "results": [
                oa_raw(
                    "W7", "Linear forms in the logarithms of algebraic numbers", cited=9
                )
            ]
        }

    ok, line = F.run_step(c, get=get)
    assert ok and line.startswith("admitted 1 (1 new)")
    assert list(F.load_store(c / "fringe.jsonl")) == ["W7"]


def test_a_fringe_paper_that_became_core_is_one_record_and_is_pruned(tmp_path):
    """Regression (20 Dec): a fringe row whose paper a later hop admits as core must not give two records."""
    cdir = tmp_path / "work" / "corpus"
    cdir.mkdir(parents=True)
    (cdir / "INDEX.jsonl").write_text(
        json.dumps({"key": "W1", "ids": {"oa": "W1"}}) + "\n", encoding="utf-8"
    )
    store = {
        k: {"oa": k, "title": k, "fringe_of": ["W9"], "fringe_reason": "cited-by-core"}
        for k in ("W1", "W2")
    }
    F.save_store(store, cdir / "fringe.jsonl")
    assert [r["id"] for r in F.records(cdir / "fringe.jsonl")] == ["fringe:W2"]
    assert F.prune(store, F.core_ids(cdir)) == ["W1"]
    assert sorted(store) == ["W2"]


def test_a_core_copy_under_another_id_still_wins_over_the_fringe_row(tmp_path):
    """#465: the core copy may carry another id (unresolved fresh.py hit, second OpenAlex record): match DOI / arXiv."""
    cdir = tmp_path / "work" / "corpus"
    cdir.mkdir(parents=True)
    core = [
        {"key": "ax:2401.00001", "ids": {"arxiv": "2401.00001"}},
        {"key": "W50", "ids": {"oa": "W50", "doi": "https://doi.org/10.1000/ABC"}},
    ]
    (cdir / "INDEX.jsonl").write_text(
        "".join(json.dumps(r) + "\n" for r in core), encoding="utf-8"
    )
    base = {"fringe_of": ["W9"], "fringe_reason": "cited-by-core"}
    store = {
        "W1": {**base, "doi": "10.48550/arxiv.2401.00001"},
        "W2": {**base, "doi": "10.1000/abc"},
        "W3": {**base, "doi": "10.1000/other", "arxiv": "2401.00002"},
        "W4": {**base, "doi": "10.1000/abc", "fringe_reason": "retagged"},
    }
    store = {k: {**r, "oa": k, "title": k} for k, r in store.items()}
    F.save_store(store, cdir / "fringe.jsonl")
    ids = [r["id"] for r in F.records(cdir / "fringe.jsonl")]
    assert ids == ["fringe:W3", "fringe:W4"]
    assert F.prune(store, F.core_ids(cdir)) == ["W1", "W2"]
    assert sorted(store) == ["W3", "W4"]


def _review_dir(tmp_path: Path) -> Path:
    c = tmp_path / "work" / "corpus"
    c.mkdir(parents=True)
    nodes = {f"Wc{i}": {"refs": ["W1"] if i < 3 else []} for i in range(4)}
    (c / "snow.json").write_text(json.dumps({"nodes": nodes, "edges": []}))
    (c / "INDEX.jsonl").write_text(
        "".join(json.dumps({"key": k}) + "\n" for k in nodes)
    )
    (c / F.POOL).write_text(
        json.dumps({"oa": "W1", "core": "Wc3", "dir": "cites"}) + "\n"
    )

    def row(oa: str, links: list[str], reason: str = "cited-by-core", **kw: str):
        return F.fringe_row(meta(oa, "Title " + oa) | kw, links, reason, "2026-12-21")

    F.save_store(
        {
            "W1": row("W1", ["Wc0"]),
            "W2": row("W2", ["Wc0", "Wc1"], arxiv="2101.00001"),
            "W3": row("W3", ["Wc0", "seedX"]),  # a non-core link does not count
            "W4": row("W4", ["Wc0", "Wc1", "Wc2", "Wc3"], "retagged"),
        },
        c / "fringe.jsonl",
    )
    con = sqlite3.connect(c / "unified.sqlite")
    con.execute("CREATE TABLE links(src TEXT, rel TEXT, dst TEXT)")
    con.executemany(
        "INSERT INTO links VALUES(?, 'mentions', ?)",
        [
            ("notes:n-1", "arxiv:2101.00001"),
            ("notes:n-1", "fringe:W2"),  # the same note counts once
            ("notes:n-2", "doi:10.48550/arxiv.2101.00001"),
            ("parts:x", "arxiv:2101.00001"),
        ],
    )
    con.commit()
    con.close()
    return c


def test_review_lists_by_core_links_and_note_mentions(tmp_path):
    c = _review_dir(tmp_path)
    got, notes_ok = F.review(c, min_core=4, min_notes=2)
    assert notes_ok
    assert [(x["oa"], x["core"], x["notes"]) for x in got] == [
        ("W1", 4, 0),  # 3 reference lists + 1 pool hit
        ("W2", 2, 2),
    ]
    assert "notes>=2" in F.review_line(got[1])
    before = (c / "fringe.jsonl").read_text()
    assert F.main(["--review", "--corpus-dir", str(c)]) == 0
    assert (c / "fringe.jsonl").read_text() == before  # lists only
    (c / "unified.sqlite").unlink()
    got, notes_ok = F.review(c, min_core=4, min_notes=2)
    assert not notes_ok and [x["oa"] for x in got] == ["W1"]


def test_review_nightly_section_is_written_once(tmp_path, monkeypatch):
    c = _review_dir(tmp_path)
    monkeypatch.setattr(F, "REVIEW_MIN_CORE", 4)
    out = c / "PRIOR-NEW.md"
    out.write_text("## 2026-12-21\n\n### Other\n\nkeep\n")
    for _ in range(2):
        assert F.review_nightly(c, "2026-12-21")[0]
    text = out.read_text()
    assert text.count("### Fringe promotion candidates") == 1 and "keep" in text


def test_a_hop_cannot_re_add_a_retagged_paper(root):
    """Regression (#465): after --retag, a snowball or search hop returning the paper made it core again."""
    c = root / "work" / "corpus"
    F.save_store(
        {
            "W5": F.fringe_row(
                meta("W5", "Moved") | {"arxiv": "2101.00005"},
                [],
                "retagged",
                "2026-12-21",
            )
        },
        c / "fringe.jsonl",
    )

    def run(cmd: list[str], cwd: Path) -> tuple[int, str]:
        snow = Path(cwd) / "work" / "corpus" / "snow.json"
        st = json.loads(snow.read_text())
        st["nodes"]["W5"] = {"title": "Moved"}  # the same OpenAlex id
        st["nodes"]["ax:2101.00005"] = {"arxiv": "2101.00005"}  # a synthetic copy
        st["nodes"]["W6"] = {"title": "New"}
        snow.write_text(json.dumps(st))
        return 0, "ok"

    from principia import corpus_refresh as cr

    for step in (cr.s_merge, cr.s_hop3):
        stage = root / f"stage-{step.__name__}"
        ctx = cr.Ctx(root, stage, "2026-12-21", None, run, None)
        cr.stage_dir(ctx)
        ok, line = step(ctx)
        assert ok and "2 retagged kept out" in line
        nodes = json.loads((ctx.cor / "snow.json").read_text())["nodes"]
        assert "W6" in nodes and "W5" not in nodes and "ax:2101.00005" not in nodes
