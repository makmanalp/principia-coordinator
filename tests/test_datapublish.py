"""`./p data publish` and the chores `pack` step with a fake `gh api`: nothing touches GitHub."""

from __future__ import annotations

import datetime as dt
import json
import subprocess
from pathlib import Path
from typing import Any
from urllib.parse import parse_qs, urlparse

import pytest

from principia import chores, datapack, datapublish, guard

REPO = "o/r"
TODAY = dt.date(2026, 12, 31)


def rel(tag: str, rid: int, **kw: Any) -> dict[str, Any]:
    return {"tag_name": tag, "id": rid, "draft": False, **kw}


class FakeGh:
    def __init__(self, releases: list[dict[str, Any]] | None = None) -> None:
        self.releases = releases or []
        self.assets: dict[str, int] = {}
        self.log: list[str] = []
        self.fail: str = ""  # a substring of the call that fails
        self.status = 403
        self.shrink = False

    def __call__(
        self, args: list[str], timeout: float
    ) -> subprocess.CompletedProcess[str]:
        method = args[args.index("-X") + 1] if "-X" in args else "GET"
        url = next(a for a in args if a.startswith(("repos/", "https://")))
        self.log.append(f"{method} {url}")
        if self.fail and self.fail in self.log[-1]:
            return subprocess.CompletedProcess(
                args, 1, "", f"gh: nope (HTTP {self.status})"
            )
        body: Any = None
        if method == "GET" and url.startswith(f"repos/{REPO}/releases?"):
            body = self.releases
        elif method == "POST" and url == f"repos/{REPO}/releases":
            assert "draft=true" in args
            body = {
                "id": 99,
                "upload_url": "https://uploads.github.com/repos/o/r/releases/99/assets{?name,label}",
            }
        elif method == "POST" and url.startswith("https://uploads.github.com/"):
            assert "Content-Type: application/octet-stream" in args
            size = Path(args[args.index("--input") + 1]).stat().st_size
            self.assets[parse_qs(urlparse(url).query)["name"][0]] = size - self.shrink
            body = {}
        elif method == "GET" and "/assets" in url:
            body = [
                {"name": n, "size": s, "state": "uploaded"}
                for n, s in self.assets.items()
            ]
        return subprocess.CompletedProcess(
            args, 0, "" if body is None else json.dumps(body), ""
        )


def fake_pack(out: Path) -> None:
    whole = out / "principia-data-x.tar.zst"
    whole.write_bytes(b"a" * 2500)
    (out / f"{whole.name}.manifest.json").write_text("{}")
    datapack.split_pack(whole, 1000)


def publish(gh: FakeGh, **kw: Any) -> str:
    kw.setdefault("packer", fake_pack)
    backend = datapublish.GitHubReleases(REPO, gh)
    return datapublish.publish(backend, today=TODAY, **kw)


def test_create_upload_verify_publish_order() -> None:
    gh = FakeGh([rel("data-2026-12-31", 1), rel("v1.0", 2)])
    assert publish(gh) == "data-2026-12-31-2"
    kinds = [c.split()[0] for c in gh.log]
    assert kinds[:2] == ["GET", "POST"]
    ups = [i for i, c in enumerate(gh.log) if "uploads.github.com" in c]
    check = gh.log.index(f"GET repos/{REPO}/releases/99/assets?per_page=100")
    flip = gh.log.index(f"PATCH repos/{REPO}/releases/99")
    assert len(ups) == 5 and max(ups) < check < flip  # 3 parts, index, manifest
    # the older same-day release is pruned after publishing; v1.0 is not ours
    assert gh.log[flip + 1 :] == [
        f"DELETE repos/{REPO}/releases/1",
        f"DELETE repos/{REPO}/git/refs/tags/data-2026-12-31",
    ]


def test_size_mismatch_leaves_the_draft() -> None:
    gh = FakeGh()
    gh.shrink = True
    with pytest.raises(datapublish.PublishError, match="differ(.|\n)*releases/99"):
        publish(gh)
    assert not any(c.startswith(("PATCH", "DELETE")) for c in gh.log)


@pytest.mark.parametrize("status", [403, 404])
@pytest.mark.parametrize("where", ["releases?", f"POST repos/{REPO}/releases"])
def test_refused_access_has_a_clear_message(status: int, where: str) -> None:
    gh = FakeGh()
    gh.fail, gh.status = where, status
    with pytest.raises(datapublish.PublishError, match="access to o/r not enabled"):
        publish(gh)


CLOUD_403 = (
    "gh: Creating, editing, or deleting releases is not permitted for this session type"
    " (HTTP 403)"
)


def cloud_gh(args: list[str], timeout: float) -> subprocess.CompletedProcess[str]:
    """31 Dec trial (Coda): GET releases 200, POST releases 403, draft or not."""
    if "-X" in args:
        return subprocess.CompletedProcess(args, 1, "", CLOUD_403)
    return subprocess.CompletedProcess(args, 0, "[]", "")


def test_session_without_release_writes_is_refused_before_packing(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    packed: list[Path] = []
    backend = datapublish.GitHubReleases(REPO, cloud_gh)
    with pytest.raises(datapublish.SessionRefused):
        datapublish.publish(backend, packer=packed.append, today=TODAY)
    assert packed == []
    real = datapublish.GitHubReleases
    monkeypatch.setattr(datapublish, "GitHubReleases", lambda r: real(r, cloud_gh))
    monkeypatch.delenv("PRINCIPIA_CHORES_STEP", raising=False)
    with pytest.raises(datapublish.SessionRefused):
        datapublish.run_cli(REPO)
    monkeypatch.setenv("PRINCIPIA_CHORES_STEP", "pack")
    datapublish.run_cli(REPO)  # under chores: exit 0 and a status line, so no ALERT
    got = capsys.readouterr()
    status = chores.chores_status.parse(got.out + got.err)
    assert status and status["status"] == "ok" and "skipped" in status["detail"]
    rec = {"status": "ok", "counts": chores.parse_pack(got.out)}
    assert "cannot write releases" in chores.counts_text("pack", rec)  # one line, said


def test_failed_pack_drops_the_empty_draft() -> None:
    gh = FakeGh()

    def boom(out: Path) -> None:
        raise datapack.PackError("refused: low disk")

    with pytest.raises(datapublish.PublishError, match="low disk"):
        publish(gh, packer=boom)
    assert gh.log[-1] == f"DELETE repos/{REPO}/releases/99"


def test_dry_run_writes_nothing() -> None:
    gh = FakeGh([rel("data-2026-12-01", 1)])
    publish(gh, dry_run=True)
    assert all(c.startswith("GET") for c in gh.log)


def test_retention_picks_tags() -> None:
    tags = [
        "data-2026-12-31",
        "data-2026-12-31-2",
        "data-2026-12-30",
        "data-2026-12-29",
        "data-2026-12-28",  # same ISO week as the 31st
        "data-2026-12-27",  # week 52
        "data-2026-12-26",
        "data-2026-12-20",  # week 51
        "data-2026-12-13",  # week 50
        "data-2026-12-06",  # week 49: a fifth week
        "v1.0",
        "data-latest",
    ]
    keep, drop = datapublish.retention(tags, daily=3, weekly=4)
    assert keep == [
        "data-2026-12-31-2",
        "data-2026-12-30",
        "data-2026-12-29",
        "data-2026-12-27",
        "data-2026-12-20",
        "data-2026-12-13",
    ]
    assert drop == [
        "data-2026-12-31",
        "data-2026-12-28",
        "data-2026-12-26",
        "data-2026-12-06",
    ]
    assert datapublish.retention(["data-2026-01-01"], 0, 0) == (["data-2026-01-01"], [])


def pack_plan(*argv: str) -> str | None:
    opts = chores.build_parser().parse_args(list(argv))
    ctx = chores.Ctx(
        root=Path("."), rundir=Path("."), state=chores.new_state(), opts=opts
    )
    return chores.default_steps()["pack"].skip_if(ctx)


def test_chores_pack_step_runs_only_when_due(monkeypatch: pytest.MonkeyPatch) -> None:
    now = dt.datetime.now(dt.timezone.utc)
    stamp = lambda days: [  # noqa: E731
        rel(
            "data-2026-12-01",
            1,
            published_at=(now - dt.timedelta(days=days)).isoformat(),
        )
    ]
    calls: list[str] = []

    def listing(releases: list[dict[str, Any]]) -> None:
        def f(repo: str) -> list[dict[str, Any]]:
            calls.append(repo)
            return releases

        monkeypatch.setattr(datapublish, "list_releases", f)

    listing(stamp(1))
    assert "1.0 days old" in (pack_plan() or "")
    assert pack_plan("--pack") is None
    n = len(calls)
    assert "dry run" in (pack_plan("--dry-run") or "") and len(calls) == n
    listing(stamp(8))
    assert pack_plan() is None
    listing([])
    assert pack_plan() is None


def test_chores_pack_failure_alerts_but_does_not_fail(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("PRINCIPIA_CHORES_DIR", str(tmp_path / "c"))
    monkeypatch.setattr(guard, "free_gb", lambda p: 50.0)
    opts = chores.build_parser().parse_args(["--only", "pack", "--pack"])
    opts.argv = []
    out: list[str] = []
    res = chores.run_chores(
        opts,
        steps=chores.default_steps(),
        root=tmp_path,
        runner=lambda *a: 1,
        say=out.append,
    )
    assert res.code == chores.PARTIAL_RC
    assert any(line.startswith("pack partial") for line in out)


def test_p_front_door_knows_publish() -> None:
    """31 Dec: the verb was added to datapack but `./p data publish` only printed the usage."""
    root = Path(__file__).resolve().parents[1]
    r = subprocess.run(
        [str(root / "p"), "data", "publish", "--help"],
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert r.returncode == 0 and "--keep-weekly" in r.stdout


def test_next_tag_never_fills_a_gap_below_a_kept_release() -> None:  # 31 Dec: new pack deleted by retention
    import datetime as _dt

    from principia import datapublish

    d = _dt.date(2026, 12, 31)
    assert datapublish.next_tag([], d) == "data-2026-12-31"
    assert datapublish.next_tag([{"tag_name": "data-2026-12-31-2"}], d) == "data-2026-12-31-3"
    tag = datapublish.next_tag([{"tag_name": "data-2026-12-31-2"}], d)
    keep, delete = datapublish.retention(["data-2026-12-31-2", tag])
    assert tag in keep and delete == ["data-2026-12-31-2"]
