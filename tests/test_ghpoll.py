"""ghpoll (#370): parsing, since/seen logic, scoring, has-Lean count, digest section, CLI. Recorded API shapes, no network."""

import datetime
import json
from pathlib import Path
from typing import Any

import pytest

from principia import ghpoll

FX = json.loads(
    (Path(__file__).parent / "data" / "ghpoll" / "fixture.json").read_text()
)
BIG = FX["search"]["items"][0][
    "full_name"
]  # EvanOman/collatz-lean: 250 .lean files in the fixture tree
A11 = "selectist377/A11-Induced-Collatz-Dynamics"
A11_BLOCK = "selectist377/A11-Block-Arithmetic-Theory"
TODAY = datetime.date(2026, 12, 19)


class FakeGh:
    """Stands in for `gh`: answers from the fixture and records every call."""

    def __init__(self, fx: dict[str, Any] = FX) -> None:
        self.fx, self.calls = fx, []

    def __call__(self, args: list[str]) -> str:
        self.calls.append(args)
        if args[:2] == ["search", "code"]:
            return json.dumps(self.fx["code"])
        if "search/repositories" in args:
            q = next(a for a in args if a.startswith("q="))
            return json.dumps(self.fx["search"] if "collatz" in q else {"items": []})
        path = args[1]
        if path.endswith("/git/trees/HEAD?recursive=1"):
            return json.dumps(
                self.fx["trees"].get(path.split("/git/")[0][6:], {"tree": []})
            )
        if path.endswith("/readme"):
            r = self.fx["readmes"].get(path[6:-7])
            if r is None:
                raise _lit_unavailable("404", "other")
            return json.dumps(r)
        return json.dumps(
            dict(
                self.fx["repo_extra"],
                full_name=path[6:],
                html_url="https://github.com/" + path[6:],
            )
        )


def _lit_unavailable(msg: str, code: str | None = None) -> Exception:
    from principia import lit

    return lit.Unavailable(msg, code)


def nosleep(_: float) -> None:
    pass


def run(tmp_path: Path, call: FakeGh | None = None, **kw: Any) -> dict[str, Any]:
    return ghpoll.run(
        call=call or FakeGh(), sdir=tmp_path / "gp", today=TODAY, sleep=nosleep, **kw
    )


def test_paper_links_doi_and_arxiv() -> None:
    text = "See https://doi.org/10.5281/zenodo.1234567. and arXiv:2501.01234 and https://arxiv.org/abs/2501.01234v2"
    assert ghpoll.paper_links(text) == [
        "doi:10.5281/zenodo.1234567",
        "arxiv:2501.01234",
    ]
    assert ghpoll.paper_links("no links, version 10.5 here") == []


def test_paper_links_trims_markup() -> None:
    text = "[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.20513444.svg)](https://doi.org/10.5281/zenodo.20513444) `10.5281/zenodo.24750297` {10.48550/arxiv.2609.25199} (10.1016/0022-314x(87)90001-3) 10.1016/0022-314x(87"
    assert ghpoll.paper_links(text) == [
        "doi:10.5281/zenodo.20513444",
        "doi:10.5281/zenodo.24750297",
        "doi:10.48550/arxiv.2609.25199",
        "doi:10.1016/0022-314x(87)90001-3",
        "doi:10.1016/0022-314x",
    ]


def test_count_lean_caps_and_truncation() -> None:
    tree = {
        "tree": [{"path": f"a{i}.lean", "type": "blob"} for i in range(5)]
        + [{"path": "d.lean", "type": "tree"}]
    }
    assert ghpoll.count_lean(tree) == (
        5,
        False,
    )  # a directory named x.lean is not a file
    assert ghpoll.count_lean(tree, cap=3) == (3, True)
    assert ghpoll.count_lean({"tree": [], "truncated": True}) == (0, True)


def test_score_orders_lean_over_noise() -> None:
    lean = {
        "lean_files": 30,
        "stars": 1,
        "readme_len": 100,
        "papers": [],
        "found_by": [],
    }
    noise = {
        "lean_files": 0,
        "stars": 1,
        "readme_len": 100,
        "papers": [],
        "found_by": [],
    }
    papers = dict(noise, papers=["doi:10.1/x"])
    assert ghpoll.score(lean) > ghpoll.score(papers) > ghpoll.score(noise) >= 0
    assert ghpoll.score(dict(lean, lean_files=500)) == ghpoll.score(
        dict(lean, lean_files=20)
    )  # capped
    assert ghpoll.score(dict(noise, found_by=["code:lean"])) == ghpoll.score(noise) + 10
    assert (
        ghpoll.score(dict(noise, full_name="a/collatz-lean")) == ghpoll.score(noise) + 8
    )
    assert (
        ghpoll.score(dict(noise, description="the 3x+1 problem"))
        == ghpoll.score(noise) + 8
    )


def test_run_ranks_and_fills_fields(tmp_path: Path) -> None:
    res = run(tmp_path)
    names = [r["full_name"] for r in res["repos"]]
    assert names[0] == BIG
    big = res["repos"][0]
    assert (
        big["lean_files"] == 200 and big["lean_capped"]
    )  # 250 in the tree, capped at 200
    assert (
        big["readme_len"] == 3000
        and "code:lean" in big["found_by"]
        and "repo:collatz" in big["found_by"]
    )
    by = {r["full_name"]: r for r in res["repos"]}
    a11 = by[A11]
    assert a11["papers"] == ["doi:10.5281/zenodo.1234567", "arxiv:2501.01234"]
    assert (
        a11["license"] == "none"
        and a11["created"] == "2026-12-10"
        and a11["pushed"] == "2026-12-14"
    )
    block = by[A11_BLOCK]
    assert (
        block["lean_files"] == 1
        and not block["lean_capped"]
        and block["license"] == "MIT"
    )
    assert block["description"] == "Block arithmetic theory"  # newlines folded
    assert (
        by["selectist377/A11-Induced-Collatz-Cycle-Analysis"]["readme_len"] == 0
    )  # no README: 404 would be an error
    scores = [r["score"] for r in res["repos"]]
    assert scores == sorted(scores, reverse=True)


def test_since_goes_into_the_query_and_defaults(tmp_path: Path) -> None:
    gh = FakeGh()
    run(tmp_path, gh, since="2026-12-01")
    qs = [a for c in gh.calls for a in c if a.startswith("q=")]
    assert qs and all("pushed:>=2026-12-01" in q for q in qs)
    # the first run recorded last_run: the next default is one day before it
    assert (
        ghpoll.default_since(ghpoll.load_state(tmp_path / "gp"), TODAY) == "2026-12-18"
    )
    assert ghpoll.default_since({}, TODAY) == "2026-11-19"


def test_second_run_reports_only_new_or_updated(tmp_path: Path) -> None:
    first = run(tmp_path)
    assert first["repos"]
    again = run(tmp_path)
    assert again["repos"] == []
    assert (tmp_path / "gp" / "seen.json").exists()
    # an update (new pushed_at) brings the repo back
    fx = json.loads(json.dumps(FX))
    fx["search"]["items"][0]["pushed_at"] = "2026-12-18T12:00:00Z"
    upd = run(tmp_path, FakeGh(fx))
    assert [r["full_name"] for r in upd["repos"]] == [BIG]
    # --all lists seen repos again
    assert len(run(tmp_path, include_seen=True)["repos"]) == len(first["repos"])


def test_no_record_leaves_no_state(tmp_path: Path) -> None:
    run(tmp_path, record=False)
    assert not (tmp_path / "gp" / "seen.json").exists()


def test_limit_and_budget_stop(tmp_path: Path) -> None:
    res = run(tmp_path, limit=2)
    assert len(res["repos"]) == 2 and any("--limit 2" in n for n in res["notes"])

    class Spent(FakeGh):
        def __call__(self, args: list[str]) -> str:
            if "search/repositories" in args:
                raise _lit_unavailable("gh: search rate limit spent", "rate-limited")
            return super().__call__(args)

    res = run(tmp_path / "x", Spent())
    assert res["repos"] == [] and any("stopped early" in n for n in res["notes"])
    assert "last_run" not in ghpoll.load_state(
        tmp_path / "x" / "gp"
    )  # an interrupted run does not advance the date


def test_digest_section_top_ten_metadata_only(tmp_path: Path) -> None:
    res = run(tmp_path)
    lines = ghpoll.digest_section(res, top=2)
    assert lines[0] == "## New GitHub repos"
    bullets = [x for x in lines if x.startswith("- ")]
    assert len(bullets) == 2 and BIG in bullets[0] and "200+ Lean files" in bullets[0]
    assert (
        ghpoll.digest_section(None) == [] and ghpoll.digest_section({"repos": []}) == []
    )


def test_new_digest_includes_section() -> None:
    import importlib.util

    spec = importlib.util.spec_from_file_location(
        "new_digest", Path(__file__).parent.parent / "work" / "corpus" / "new_digest.py"
    )
    assert spec and spec.loader
    nd = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(nd)
    md = nd.render({}, {}, set(), {}, 8, TODAY, ["## New GitHub repos", "", "- x"])
    assert md.rstrip().endswith("- x")
    assert "## New GitHub repos" not in nd.render({}, {}, set(), {}, 8, TODAY)


def test_cli_json_and_text(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(ghpoll, "state_dir", lambda: tmp_path / "gp")
    monkeypatch.setattr(ghpoll, "default_call", FakeGh())
    monkeypatch.setattr(ghpoll.time, "sleep", nosleep)
    assert ghpoll.main(["--since", "2026-12-01", "--json"]) == 0
    out = json.loads(capsys.readouterr().out)
    assert out["since"] == "2026-12-01" and out["repos"][0]["full_name"] == BIG
    assert ghpoll.latest() is not None
    assert ghpoll.main(["--since", "2026-12-01", "--all"]) == 0
    text = capsys.readouterr().out
    assert BIG in text and "lean 200+" in text
    assert ghpoll.main(["--since", "yesterday"]) == 2


class PagedGh:
    """`api search/repositories` over a fixed set of repos, honouring the pushed: range, pages and the result cap."""

    def __init__(self, repos: list[dict[str, Any]], cap: int = 1000) -> None:
        self.repos, self.cap = repos, cap
        self.queries: list[str] = []

    def __call__(self, args: list[str]) -> str:
        fields = dict(a.split("=", 1) for a in args if "=" in a)
        q = fields["q"].split("pushed:", 1)[1]
        self.queries.append(q)
        if q.startswith(">="):
            lo, hi = q[2:], "9999"
        else:
            lo, hi = q.split("..")
        hi = hi if "T" in hi else hi + "T23:59:59Z"
        hits = [r for r in self.repos if lo <= r["pushed_at"] <= hi]
        page, per = int(fields["page"]), int(fields["per_page"])
        items = hits[: self.cap][(page - 1) * per : page * per]
        return json.dumps({"total_count": len(hits), "items": items})


def _repos(n: int, days: int) -> list[dict[str, Any]]:
    return [
        {
            "full_name": f"u/collatz-{i}",
            "pushed_at": f"2026-12-{1 + i % days:02d}T{i % 24:02d}:00:00Z",
        }
        for i in range(n)
    ]


def test_search_reads_every_page() -> None:
    """The miss of 23 Dec: one page of 30 newest repos, so a repo ranked 18th of its window was never seen."""
    gh = PagedGh(_repos(140, 5))
    got = ghpoll.search_repos(gh, "collatz", "2026-12-01", nosleep)
    assert {r["full_name"] for r in got} == {f"u/collatz-{i}" for i in range(140)}
    assert len(gh.queries) == 2  # the second page holds 40 of them


def test_search_splits_a_window_over_the_cap(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(ghpoll, "SEARCH_CAP", 100)
    gh = PagedGh(_repos(300, 6), cap=100)
    notes: list[str] = []
    got = ghpoll.search_repos(
        gh, "collatz", "2026-12-01", nosleep, until="2026-12-06", notes=notes
    )
    assert len(got) == 300 and not notes
    assert "2026-12-01..2026-12-06" in gh.queries
    assert any(q != "2026-12-01..2026-12-06" for q in gh.queries)


def test_search_waits_out_a_spent_budget() -> None:
    gh = PagedGh(_repos(3, 1))
    fails = [_lit_unavailable("spent", "rate-limited")]
    slept: list[float] = []

    def call(args: list[str]) -> str:
        if fails:
            raise fails.pop()
        return gh(args)

    assert len(ghpoll.search_repos(call, "collatz", "2026-12-01", slept.append)) == 3
    assert slept[0] == ghpoll.RATE_WAIT


def test_repos_beyond_limit_stay_pending(tmp_path: Path) -> None:
    first = run(tmp_path, limit=1, since="2026-12-01")
    state = ghpoll.load_state(tmp_path / "gp")
    assert len(first["repos"]) == 1 and state["pending"]
    second = run(tmp_path, since="2026-12-23")
    assert set(state["pending"]) <= {r["full_name"] for r in second["repos"]}
    assert not ghpoll.load_state(tmp_path / "gp")["pending"]
