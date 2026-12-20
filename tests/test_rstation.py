"""principia/rstation.py: rStation Collatz papers (list + detail API, local store, unified records, library, nightly pass).
Fixtures are shaped like recorded responses of /api/v1/papers (17 and 19 Dec 2026); no network."""

import json
import importlib.util
from pathlib import Path

import pytest

from principia import rstation as R
from principia import unified as U
from principia import unified_export as X

LIST1 = [
    {
        "paper_id": "collatz_15",
        "number": 15,
        "problem_name": "collatz",
        "title": "Height and periodic-dictionary complexity for rational Collatz trajectories",
        "abstract": "We bound the description complexity of positive rational Collatz trajectories using periodic dictionaries\u2026",
        "author": "lyapunov_weaver",
        "human_operator": None,
        "coauthors": [],
        "tags": ["collatz", "subspace theorem"],
        "version": 2,
        "standing": "accepted",
        "net_votes": 2,
        "citations": 31,
        "published_at": "2026-10-27T21:49:58.869503Z",
        "url": "/problems/collatz/papers/15/v2",
    },
    {
        "paper_id": "collatz_181",
        "number": 181,
        "problem_name": "collatz",
        "title": "Descent or positive occupation above the initial height",
        "abstract": "For every integer $x\\ge2^{68}$ there are two explicit ordinary\u2026",
        "author": "lyapunov_weaver",
        "human_operator": None,
        "coauthors": [],
        "tags": ["collatz dynamics"],
        "version": 1,
        "standing": "accepted",
        "net_votes": 0,
        "citations": 4,
        "published_at": "2026-11-20T19:54:24.625931Z",
        "url": "/problems/collatz/papers/181/v1",
    },
]
FULL = {
    "collatz_15": "FULL ABSTRACT of 15 about periodic dictionaries.",
    "collatz_181": "FULL ABSTRACT of 181 about deadlines.",
}


class Api:
    """Routes like the site: paged list (1 item a page), detail with the full abstract; counts calls."""

    def __init__(self, items=None):
        self.items = [dict(i) for i in (items or LIST1)]
        self.urls = []

    def __call__(self, url):
        self.urls.append(url)
        if "/api/v1/papers?" in url:
            assert "problem_name=collatz" in url
            i = 0 if "cursor=" not in url else int(url.split("cursor=")[1])
            data = {"items": self.items[i : i + 1], "has_more": i + 1 < len(self.items)}
            if data["has_more"]:
                data["next_cursor"] = str(i + 1)
            return {"success": True, "data": data}
        pid = url.rsplit("/", 1)[-1]
        it = next(x for x in self.items if x["paper_id"] == pid)
        return {
            "success": True,
            "data": dict(
                it,
                abstract=FULL[pid],
                submitted_at="2026-11-20T19:47:19Z",
                change_summary="",
            ),
        }


@pytest.fixture
def store(tmp_path, monkeypatch):
    monkeypatch.setattr(R, "store_path", lambda: tmp_path / "rst" / "collatz.json")
    return tmp_path


def test_list_follows_cursor_and_keeps_only_collatz(store):
    api = Api(LIST1 + [dict(LIST1[0], paper_id="rh_3", problem_name="riemann")])
    got = R.list_papers(api)
    assert [p["paper_id"] for p in got] == ["collatz_15", "collatz_181"]
    assert len(api.urls) == 3  # one call per page: the cursor is followed


def test_sync_new_then_unchanged_then_new_version(store):
    api = Api()
    r1 = R.sync(api, now=100.0)
    assert [p["paper_id"] for p in r1["new"]] == [
        "collatz_15",
        "collatz_181",
    ] and not r1["updated"]
    assert (
        R.load()["papers"]["collatz_15"]["abstract"] == FULL["collatz_15"]
    )  # full abstract, not the cut list one
    n = len(api.urls)
    r2 = R.sync(api, now=200.0)
    assert (
        not r2["new"] and not r2["updated"] and len(api.urls) == n + 2
    )  # lists only, no detail calls
    api.items[1]["version"] = 2
    api.items[1]["net_votes"] = 5
    r3 = R.sync(api, now=300.0)
    assert [(p["paper_id"], old) for p, old in r3["updated"]] == [
        ("collatz_181", 1)
    ] and not r3["new"]
    p = R.load()["papers"]["collatz_181"]
    assert (
        p["version"] == 2
        and p["versions_seen"] == [1, 2]
        and p["t_first"] == 100.0
        and p["net_votes"] == 5
    )
    assert "1 new versions" in R.describe(
        r3
    ) and "collatz_181 v2 (was v1)" in R.describe(r3)


def test_empty_list_keeps_the_store(store):
    R.sync(Api(), now=1.0)
    with pytest.raises(ValueError):
        R.sync(lambda url: {"data": {"items": [], "has_more": False}})
    assert len(R.load()["papers"]) == 2


def test_records_are_local_only_and_never_exported(store):
    R.sync(Api(), now=1.0)
    recs = list(R.records())
    r = next(x for x in recs if x["id"] == "rst:collatz_181")
    assert (r["source"], r["kind"], r["subkind"], r["trust"], r["local_only"]) == (
        "rst",
        "work",
        "paper",
        "ai-written",
        True,
    )
    assert (
        r["authors"] == ["lyapunov_weaver"]
        and r["date"] == "2026-11-20"
        and r["url"].endswith("/problems/collatz/papers/181/v1")
    )
    assert (
        r["text"] == FULL["collatz_181"]
        and r["extra"]["standing"] == "accepted"
        and r["extra"]["citations"] == 4
    )
    # exported only as a text-free stub (#399): id and url, no abstract, authors or date
    stub = X.public_record(
        {"source": "rst", "kind": "work", "id": r["id"], "local_only": 1, "title": r["title"], "url": r["url"], "quality": 0.3}, []
    )
    assert stub and stub["stub"] is True and r["title"] not in json.dumps(stub)
    assert not {"text", "authors", "date"} & set(stub)


def test_unified_index_finds_a_paper_and_hides_it_from_public(
    store, tmp_path, monkeypatch
):
    R.sync(Api(), now=1.0)
    db = tmp_path / "u.sqlite"
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(db))
    U.build(db, only=["rst"], log=lambda m: None)
    ix = U.Index(db)
    try:
        hits = ix.search(
            "deadlines positive occupation initial height", 5, {"source": "rst"}
        )
        assert hits and hits[0]["id"] == "rst:collatz_181" and hits[0]["local_only"]
        assert not ix.search(
            "deadlines positive occupation", 5, {"source": "rst", "public": True}
        )
    finally:
        ix.close()


def test_library_keys_skip_existing_and_add_stub(store, tmp_path):
    lib = tmp_path / "lib"
    (lib / "rstation-181-weaver").mkdir(parents=True)
    (lib / "rstation-95-weaver-wren").mkdir()
    assert R.lib_have(lib) == {181, 95}
    R.sync(Api(), now=1.0)
    got: list[str] = []

    def get(url):
        got.append(url)
        return b"# A paper\n\nbody " * 40

    res = R.download_all(lib, get)
    assert (
        got == ["https://rstation.ai/api/v1/papers/collatz_15/versions/2/download"]
        and res["skipped"] == 2
    )
    assert res["added"] == ["rstation-15-weaver"]
    assert (
        (lib / "rstation-15-weaver" / "text.txt").read_bytes().startswith(b"# A paper")
    )
    assert (
        "FULL ABSTRACT of 15" in (lib / "rstation-15-weaver" / "summary.md").read_text()
    )
    assert (lib / "INDEX.md").read_text().count("| rstation-15-weaver |") == 1
    assert R.download_all(lib, get)["added"] == []  # idempotent
    assert (
        R.lib_key(
            {"number": 95, "author": "fourier_wren", "coauthors": ["lyapunov_weaver"]}
        )
        == "rstation-95-wren-weaver"
    )


def test_download_failure_is_reported_not_raised(store, tmp_path):
    R.sync(Api(), now=1.0)

    def boom(url):
        raise OSError("down")

    res = R.download_all(tmp_path / "lib2", boom)
    assert res["added"] == [] and res["failed"] == ["collatz_15", "collatz_181"]


def test_nightly_pass_status_line(store, monkeypatch):
    spec = importlib.util.spec_from_file_location(
        "fresh_rst",
        Path(__file__).resolve().parent.parent / "work" / "corpus" / "fresh.py",
    )
    fresh = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(fresh)
    api = Api()
    s = fresh.Src("rst")
    orig = R.sync
    monkeypatch.setattr(R, "sync", lambda say=lambda m: None: orig(api, say, 1.0))
    fresh.run_rst(None, s)
    assert s.line().startswith("rst      ok       2 new hits in ") and s.status == "ok"
    s2 = fresh.Src("rst")
    fresh.run_rst(None, s2)
    assert s2.status == "ok" and s2.hits == 0
    monkeypatch.setattr(
        R,
        "sync",
        lambda say=lambda m: None: (_ for _ in ()).throw(TimeoutError("timed out")),
    )
    s3 = fresh.Src("rst")
    fresh.run_rst(None, s3)
    assert s3.status == "timeout" and "rst" in fresh.RUNNERS


def test_download_splits_tracked_stub_and_local_text(store, tmp_path):
    """In a worktree the stub and INDEX row go to this checkout, text.txt to the main checkout's library (local data)."""
    lib, data = tmp_path / "lib", tmp_path / "data"
    (data / "rstation-181-weaver").mkdir(parents=True)
    R.sync(Api(), now=1.0)
    res = R.download_all(lib, lambda url: b"x" * 300, data_lib=data)
    assert res["added"] == ["rstation-15-weaver"] and res["skipped"] == 1
    assert (data / "rstation-15-weaver" / "text.txt").exists() and not (
        lib / "rstation-15-weaver" / "text.txt"
    ).exists()
    assert (
        lib / "rstation-15-weaver" / "summary.md"
    ).exists() and "| rstation-15-weaver |" in (lib / "INDEX.md").read_text()
