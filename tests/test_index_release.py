"""Versions and dated releases of the public index snapshot, the code guard, and `./p pub`'s guard. gh and git are
mocked or run in a throwaway repo; no network."""

import json
import subprocess
from pathlib import Path

import pytest

from principia import index_release as R, pub


def test_version_numbering_same_day() -> None:
    d = "2026-12-19"
    assert R.next_version("3", [], d) == ("3.2026-12-19", "index-2026-12-19")
    tags = ["index-latest", "index-2026-12-18", "index-2026-12-19"]
    assert R.next_version("3", tags, d) == ("3.2026-12-19.2", "index-2026-12-19.2")
    assert R.next_version("3", tags + ["index-2026-12-19.2"], d) == (
        "3.2026-12-19.3",
        "index-2026-12-19.3",
    )
    assert R.next_version("3", ["index-2026-12-18.5"], d)[1] == "index-2026-12-19"


def _git(root: Path, *a: str) -> str:
    return subprocess.run(
        ["git", "-C", str(root), *a], capture_output=True, text=True, check=True
    ).stdout


@pytest.fixture
def repo(tmp_path: Path) -> Path:
    r = tmp_path / "repo"
    (r / "principia").mkdir(parents=True)
    (r / "work").mkdir()
    (r / "principia" / "a.py").write_text("x = 1\n")
    (r / "work" / "data.txt").write_text("d\n")
    _git(r, "init", "-q")
    _git(r, "-c", "user.name=t", "-c", "user.email=t@t", "add", ".")
    _git(r, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "init")
    return r


def test_guard_clean_dirty_and_data_ignored(repo: Path) -> None:
    h, why = R.check_start(repo)
    assert h == R.head(repo) and why == ""
    (repo / "work" / "data.txt").write_text(
        "changed\n"
    )  # data files are expected to change
    assert R.check_start(repo)[1] == ""
    (repo / "principia" / "a.py").write_text("x = 2\n")
    h, why = R.check_start(repo)
    assert (
        h == ""
        and "uncommitted code changes" in why
        and "a.py" in why
        and "\n" not in why
    )


def test_untracked_code_file_is_dirty(repo: Path) -> None:
    (repo / "principia" / "new.py").write_text("y = 1\n")
    assert "new.py" in R.check_start(repo)[1]


def test_recheck_refuses_head_move_and_dirty(repo: Path) -> None:
    start, _ = R.check_start(repo)
    assert R.check_unchanged(start, repo) == ""
    (repo / "principia" / "a.py").write_text("x = 3\n")
    assert "changed during the run" in R.check_unchanged(start, repo)
    _git(repo, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qam", "more")
    assert "HEAD moved" in R.check_unchanged(start, repo)


def _commit_file(repo: Path, rel: str) -> None:
    (repo / rel).parent.mkdir(parents=True, exist_ok=True)
    (repo / rel).write_text("new\n")
    _git(repo, "add", rel)
    _git(repo, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", rel)


def test_head_move_outside_code_paths_is_tolerated(repo: Path) -> None:
    # #568: `./p finish` commits log/ and NOTES.md during the nightly publish
    start, _ = R.check_start(repo)
    _commit_file(repo, "log/digest.md")
    _commit_file(repo, "NOTES.md")
    assert R.head(repo) != start and R.check_unchanged(start, repo) == ""
    _commit_file(repo, "principia/b.py")
    assert "code changed" in R.check_unchanged(start, repo)
    assert "HEAD moved" in R.check_unchanged("0" * 40, repo)  # unreadable diff refuses


class FakeGh:
    def __init__(self, existing: tuple[str, ...] = ()) -> None:
        self.calls: list[tuple[str, ...]] = []
        self.existing = set(existing)

    def __call__(self, *a: str) -> str:
        self.calls.append(a)
        if a[:2] == ("release", "view") and a[2] not in self.existing:
            raise RuntimeError("not found")
        return ""

    def verbs(self) -> list[tuple[str, str]]:
        return [(c[1], c[2]) for c in self.calls]


def _out(tmp_path: Path, sha: str = "aaa", **extra: str) -> Path:
    out = tmp_path / "out"
    out.mkdir(exist_ok=True)
    man = {
        "file": "unified_public.jsonl.gz",
        "records": 12345,
        "sha256": sha,
        "version": "3.2026-12-19",
        "release": "index-2026-12-19",
        "code_commit": "c0de" * 10,
        "source_commit": "5ee0",
        "url": "https://github.com/o/r/releases/download/index-latest/unified_public.jsonl.gz",
        "tables": {
            "works": {
                "file": "unified_public_works.jsonl.gz",
                "url": "https://github.com/o/r/releases/download/index-latest/unified_public_works.jsonl.gz",
            }
        },
        **extra,
    }
    (out / "unified_public.manifest.json").write_text(json.dumps(man))
    for n in (
        "unified_public.jsonl.gz",
        "unified_public_works.jsonl.gz",
        "unified_public_concepts.jsonl.gz",
    ):
        (out / n).write_bytes(b"x")
    return out


def _sqlite(tmp_path: Path) -> Path:
    p = tmp_path / "snapshot_db.py"
    p.write_text("# stub\n")
    return p


def test_publish_creates_dated_release_at_code_commit_and_moves_latest(
    repo: Path, tmp_path: Path
) -> None:
    start, _ = R.check_start(repo)
    gh = FakeGh(existing=("index-latest",))
    code, line = R.publish(
        _out(tmp_path),
        "o/r",
        start,
        {"sha256": "old"},
        _sqlite(tmp_path),
        gh=gh,
        root=repo,
    )
    assert code == 0 and "index-2026-12-19" in line
    create = next(c for c in gh.calls if c[:2] == ("release", "create"))
    assert (
        create[2] == "index-2026-12-19"
        and create[create.index("--target") + 1] == "c0de" * 10
    )
    assert any(a.endswith("snapshot_to_sqlite.py") for a in create)
    assert not any(
        a.endswith("manifest.json") for a in create
    )  # manifest goes last, in a second call
    notes = create[create.index("--notes") + 1]
    assert "releases/tag/index-latest" in notes and "record.schema.json" in notes
    edit = next(c for c in gh.calls if c[:2] == ("release", "edit"))
    ln = edit[edit.index("--notes") + 1]
    assert ln.startswith(
        "**This is [index-2026-12-19](https://github.com/o/r/releases/tag/index-2026-12-19)**"
    )
    assert "version 3.2026-12-19" in ln and "/commit/" + "c0de" * 10 in ln
    uploads = [c for c in gh.calls if c[:2] == ("release", "upload")]
    dated_up = [c for c in uploads if c[2] == "index-2026-12-19"]
    assert len(dated_up) == 1 and gh.calls.index(create) < gh.calls.index(dated_up[0])
    dm = json.loads(
        Path(dated_up[0][3]).read_text()
    )  # pinnable: its urls name the dated release, never latest
    assert (
        dm["url"]
        == "https://github.com/o/r/releases/download/index-2026-12-19/unified_public.jsonl.gz"
    )
    assert dm["tables"]["works"]["url"].startswith(
        "https://github.com/o/r/releases/download/index-2026-12-19/"
    )
    assert "index-latest" not in json.dumps(dm)
    latest_up = [c for c in uploads if c[2] == "index-latest"]
    assert latest_up[-1][3].endswith("manifest.json")  # manifest last
    assert (
        "index-latest"
        in (tmp_path / "out" / "unified_public.manifest.json").read_text()
    )  # latest keeps latest urls
    assert (
        gh.calls.index(dated_up[0])
        < gh.calls.index(latest_up[-1])
        < gh.calls.index(edit)
    )


def test_publish_unchanged_makes_no_dated_release_and_names_current_one(
    repo: Path, tmp_path: Path
) -> None:
    start, _ = R.check_start(repo)
    gh = FakeGh(existing=("index-latest",))
    old = {
        "sha256": "aaa",
        "release": "index-2026-12-18",
        "version": "3.2026-12-18",
        "code_commit": "b" * 40,
    }
    code, line = R.publish(
        _out(tmp_path, "aaa", release="index-2026-12-19"),
        "o/r",
        start,
        old,
        _sqlite(tmp_path),
        gh=gh,
        root=repo,
    )
    assert code == 0 and "unchanged" in line
    assert not any(c[:2] == ("release", "create") for c in gh.calls)
    edit = next(c for c in gh.calls if c[:2] == ("release", "edit"))
    assert "index-2026-12-18" in edit[edit.index("--notes") + 1].split("\n")[0]
    assert not any(
        c[3].endswith(".jsonl.gz") and "unified_public.jsonl" in c[3]
        for c in gh.calls
        if c[:2] == ("release", "upload")
    )


def test_publish_refuses_when_head_moves_midrun(repo: Path, tmp_path: Path) -> None:
    start, _ = R.check_start(repo)
    (repo / "principia" / "a.py").write_text("x = 9\n")
    _git(repo, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qam", "mid-run")
    gh = FakeGh()
    code, line = R.publish(
        _out(tmp_path), "o/r", start, None, _sqlite(tmp_path), gh=gh, root=repo
    )
    assert code == 1 and "HEAD moved" in line and gh.calls == []


def test_publish_refuses_without_code_commit_or_release(
    repo: Path, tmp_path: Path
) -> None:
    start, _ = R.check_start(repo)
    for k in ("code_commit", "release"):
        gh = FakeGh()
        code, line = R.publish(
            _out(tmp_path, **{k: ""}),
            "o/r",
            start,
            None,
            _sqlite(tmp_path),
            gh=gh,
            root=repo,
        )
        assert code == 1 and k.split("_")[0] in line and gh.calls == []


def test_release_tags_parses_gh_json() -> None:
    seen: list[tuple[str, ...]] = []

    def gh(*a: str) -> str:
        seen.append(a)
        return "index-latest\nindex-2026-12-19\n"

    assert R.release_tags("o/r", gh) == ["index-latest", "index-2026-12-19"]
    assert seen[0][0] == "api"  # REST: cloud sessions refuse GraphQL


def test_hf_tags_count_toward_the_next_version() -> None:
    got = R.hf_release_tags(lambda _r: {"3.2026-12-19", "3.2026-12-19.2", "main"})
    assert sorted(got) == ["index-2026-12-19", "index-2026-12-19.2"]
    assert R.next_version("3", got, "2026-12-19")[0] == "3.2026-12-19.3"

    def boom(_r: str) -> set[str]:
        raise RuntimeError("no hf")

    assert R.hf_release_tags(boom) == []


CLOUD_403 = "gh: Creating, editing, or deleting releases is not permitted for this session type (HTTP 403)"


class CloudGh(FakeGh):
    """Refuses release writes; `probe_blind` lets the probe through so only the real write shows it."""

    def __init__(self, probe_blind: bool = False) -> None:
        super().__init__(existing=("index-latest",))
        self.probe_blind = probe_blind

    def __call__(self, *a: str) -> str:
        probe = a[0] == "api"
        write = a[:2] in (("release", "create"), ("release", "upload"), ("release", "edit"))
        if write or (probe and not self.probe_blind):
            self.calls.append(a)
            raise RuntimeError(CLOUD_403)
        return super().__call__(*a)


@pytest.mark.parametrize("probe_blind", [False, True])
def test_publish_skips_release_when_session_cannot_write(
    repo: Path, tmp_path: Path, probe_blind: bool
) -> None:
    start, _ = R.check_start(repo)
    out = _out(tmp_path)
    gh = CloudGh(probe_blind)
    code, line = R.publish(out, "o/r", start, None, _sqlite(tmp_path), gh=gh, root=repo)
    assert code == 0 and line == R.SKIP_LINE and "HF upload still runs" in line
    assert (out / R.SKIPPED_MARK).is_file()
    man = json.loads((out / "unified_public.manifest.json").read_text())
    assert man["release"] == "" and man["version"] == "3.2026-12-19"
    if not probe_blind:
        assert len(gh.calls) == 1  # only the probe: no write attempted
    R.publish(out, "o/r", start, None, _sqlite(tmp_path), gh=FakeGh(), root=repo)
    assert not (out / R.SKIPPED_MARK).exists()  # a stale mark never survives


def test_other_release_failures_stay_failures(repo: Path, tmp_path: Path) -> None:
    def gh(*a: str) -> str:
        raise RuntimeError("gh: Server Error (HTTP 500)")

    assert not R.releases_refused("o/r", gh)
    start, _ = R.check_start(repo)
    with pytest.raises(RuntimeError, match="500"):
        R.publish(_out(tmp_path), "o/r", start, None, _sqlite(tmp_path), gh=gh, root=repo)


def test_pub_main_refuses_dirty_code_and_names_source_in_commit(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str], tmp_path: Path
) -> None:
    monkeypatch.setattr(
        R,
        "check_start",
        lambda root=R.ROOT: (
            "",
            "refused: uncommitted code changes (M principia/x.py); commit them first, nothing was uploaded",
        ),
    )
    assert pub.main(["msg"]) == 1
    out = capsys.readouterr().out
    assert (
        out.startswith("pub: refused: uncommitted code changes")
        and "nothing was pushed" in out
        and out.count("\n") == 1
    )

    dst = tmp_path / "exp"
    dst.mkdir()
    _git(dst, "init", "-q")
    _git(dst, "config", "user.name", "t")
    _git(dst, "config", "user.email", "t@t")
    sync = tmp_path / "sync.sh"
    sync.write_text(f"#!/bin/bash\necho hi > {dst}/f.txt\n")
    monkeypatch.setattr(R, "check_unchanged", lambda s, root=R.ROOT: "")
    ok, line = pub.run("sync it", dst, sync=sync, push=False, source="abc123")
    assert ok, line
    assert _git(dst, "log", "-1", "--format=%B").strip().endswith("from abc123")


def test_pub_run_refuses_when_head_moved_during_sync(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    dst = tmp_path / "exp"
    dst.mkdir()
    _git(dst, "init", "-q")
    _git(dst, "config", "user.name", "t")
    _git(dst, "config", "user.email", "t@t")
    sync = tmp_path / "sync.sh"
    sync.write_text("#!/bin/bash\ntrue\n")
    monkeypatch.setattr(
        R,
        "check_unchanged",
        lambda s, root=R.ROOT: (
            "refused: git HEAD moved during the run (a -> b); nothing was uploaded"
        ),
    )
    monkeypatch.setattr(R, "check_start", lambda: ("abc", ""))  # the retry's re-read
    monkeypatch.setattr(pub, "RETRY_S", 0.0)
    ok, line = pub.run("m", dst, sync=sync, push=False, source="abc")
    assert not ok and "HEAD moved" in line and "nothing was committed" in line


def test_manifest_and_hf_carry_version(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from principia import unified_hf as H

    man = {
        "version": "3.2026-12-19.2",
        "release": "index-2026-12-19.2",
        "built_at": "2026-12-19T10:00:00Z",
    }
    feats = {"id": "string"}
    cfg = {"corpus": (feats, 1, 10)}
    assert "version:" not in H.front_matter(cfg, man)
    assert "Version 3.2026-12-19.2" in H.card(
        cfg, man
    ) and "index-2026-12-19.2" in H.card(cfg, man)
    assert H.croissant(cfg, {"corpus": "0" * 64}, man)["version"] == "3.2026-12-19.2"


def test_export_hf_without_snapshot_names_the_version(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from principia import unified_hf as H

    monkeypatch.setenv("PRINCIPIA_INDEX_VERSION", "3.2026-12-19.2")
    monkeypatch.setenv("PRINCIPIA_INDEX_RELEASE", "index-2026-12-19.2")
    monkeypatch.setattr(H.X, "iter_public", lambda index=None: iter([]))
    H.export_hf(tmp_path / "hf", log=lambda m: None)
    assert "3.2026-12-19.2" in (tmp_path / "hf" / "croissant.json").read_text()
    card = (tmp_path / "hf" / "README.md").read_text()
    assert (
        "**Version 3.2026-12-19.2**" in card and "version:" not in card.split("---")[1]
    )


def test_version_info_offline_falls_back_to_first_of_today(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def boom(*a: str) -> str:
        raise RuntimeError("no network")

    got = R.version_info(None, gh=boom)
    assert got["version"].endswith(R.today()) and got["release"] == f"index-{R.today()}"


def _srcs(**n: int) -> dict[str, dict[str, int]]:
    return {"sources": {k: {"records": v} for k, v in n.items()}}


def test_check_shrink_names_source_and_honours_floor_and_allow() -> None:
    old = _srcs(github=5376, tiny=40, arxiv=1000)
    # the 30 Dec trial export: github 5376 -> 904
    bad = R.check_shrink(_srcs(github=904, tiny=0, arxiv=950), old)
    assert "github 5376 -> 904" in bad and "--allow-shrink github" in bad
    assert "arxiv" not in bad  # under 10%
    assert (
        "tiny 40 -> 0 (vanished)" in bad
    )  # a whole source gone is caught below the floor too (31 Dec)
    assert (
        R.check_shrink(_srcs(github=904, tiny=1, arxiv=950), old).count("tiny") == 0
    )  # partial small drop: floor
    assert (
        R.check_shrink(_srcs(github=904, tiny=0, arxiv=950), old, ["github", "tiny"])
        == ""
    )
    assert R.check_shrink(_srcs(github=904), old, ["all"]) == ""
    assert "arxiv 1000 -> 0" in R.check_shrink(_srcs(github=5376), old)  # vanished
    assert (
        R.check_shrink(_srcs(github=6000, arxiv=1000, tiny=40), old) == ""
    )  # growth fine
    assert R.check_shrink(_srcs(github=1), None) == ""  # first release


def test_publish_refuses_shrink_and_uploads_with_allow(
    repo: Path, tmp_path: Path
) -> None:
    start, _ = R.check_start(repo)
    out = _out(tmp_path, **_srcs(github=904))
    old = {"sha256": "old", **_srcs(github=5376)}
    gh = FakeGh(existing=("index-latest",))
    code, line = R.publish(out, "o/r", start, old, _sqlite(tmp_path), gh=gh, root=repo)
    assert code == 1 and "github 5376 -> 904" in line and gh.calls == []
    code, _ = R.publish(
        out,
        "o/r",
        start,
        old,
        _sqlite(tmp_path),
        gh=gh,
        root=repo,
        allow_shrink=["github"],
    )
    assert code == 0 and gh.calls


def _fetcher(code: int, body: str = "{}"):
    def fetch(url: str, dest: Path) -> int:
        if code == 200:
            dest.write_text(body)
        return code

    return fetch


def test_old_manifest_fetch_only_404_is_first_publish(tmp_path: Path) -> None:
    dest = tmp_path / "old.manifest.json"
    assert R.fetch_old_manifest("o/r", dest, fetch=_fetcher(200))[0] == 0
    assert dest.is_file()
    code, line = R.fetch_old_manifest("o/r", dest, fetch=_fetcher(404))
    assert code == 0 and "first publish" in line and not dest.exists()


@pytest.mark.parametrize("status", [0, 500, 502, 503, 403])
def test_old_manifest_fetch_failure_refuses(tmp_path: Path, status: int) -> None:
    """Regression (31 Dec): a timeout / DNS / 5xx used to count as 'first publish' and switch the shrink guard off."""
    dest = tmp_path / "old.manifest.json"
    dest.write_text("stale")
    code, line = R.fetch_old_manifest("o/r", dest, fetch=_fetcher(status))
    assert code == 1 and "refused" in line and "nothing was uploaded" in line
    assert not dest.exists()


def test_shrink_catches_vanished_small_source() -> None:
    old = {
        "sources": {
            "erd": {"records": 32},
            "fm": {"records": 6},
            "corpus": {"records": 1000},
        }
    }
    new = {"sources": {"corpus": {"records": 1000}}}
    why = R.check_shrink(new, old)
    assert "erd 32 -> 0" in why and "fm 6 -> 0" in why
    assert R.check_shrink(new, old, ["erd", "fm"]) == ""
