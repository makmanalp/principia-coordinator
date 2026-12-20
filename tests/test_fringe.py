"""principia/fringe.py (#260): the corpus fringe tier. Tier field, admission rule, never expanded, ranking penalty,
tier operators, and fringe never reaching public outputs. No network."""

from __future__ import annotations

import hashlib
import importlib.util
import json
import os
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


def test_records_are_local_only_and_tagged(tmp_path):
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
        r["id"] == "fringe:W9" and r["source"] == "fringe" and r["local_only"] is True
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


# ------------------------------------------------------------------ never public
def _export_lines(path: Path) -> list[str]:
    return [X.line_of(r) for r in X.iter_public(path)]


def test_fringe_never_reaches_the_public_export(tmp_path, monkeypatch):
    """The snapshot export (and the HF upload, built from it) is byte-identical with and without fringe records."""
    store = tmp_path / "fringe.jsonl"
    F.save_store(
        {
            "W9": F.fringe_row(
                meta("W9", "Linear forms in logarithms", "an abstract"),
                ["W1", "W2"],
                "cited-by-core",
                "d",
            )
        },
        store,
    )
    monkeypatch.setenv("PRINCIPIA_CORPUS_FRINGE", str(store))
    a, b2 = tmp_path / "a.sqlite", tmp_path / "b.sqlite"
    for path, with_fringe in ((a, False), (b2, True)):
        b = U.Builder(path, log=lambda m: None)
        b.insert(
            _paper(
                "corpus",
                "W1",
                "Bounds on cycles via linear forms in logarithms",
                "abstract",
            )
        )
        if with_fringe:
            assert b.sync_source("fringe")["records"] == 1
        b.regroup()
        b.close()
    la, lb = _export_lines(a), _export_lines(b2)
    assert (
        la
        and hashlib.sha256("".join(la).encode()).hexdigest()
        == hashlib.sha256("".join(lb).encode()).hexdigest()
    )
    assert not any("fringe" in x for x in lb)


def test_public_record_and_scan_refuse_fringe(tmp_path):
    row = {
        "source": "fringe",
        "kind": "work",
        "id": "fringe:W9",
        "local_only": 0,
        "extra": "{}",
        "signals": "{}",
    }
    assert X.public_record(row, ()) is None  # even if local_only were lost
    import gzip

    p = tmp_path / "s.jsonl.gz"
    with gzip.open(p, "wt") as f:
        f.write(
            json.dumps({"id": "fringe:W9", "source": "fringe", "kind": "work"}) + "\n"
        )
    assert any("fringe" in x for x in X.scan(p))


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
