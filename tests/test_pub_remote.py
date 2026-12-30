"""#596: `./p pub` never undoes a change made on GitHub; `./p pub take <N>` brings a pull request in. Offline: temporary
git repos (bare origin, export checkout, private source tree) and a stub sync script; nothing from a PR is run."""

import pathlib
import subprocess

import pytest

from principia import pub, pubtake, watchd

ID = ["-c", "user.name=Us", "-c", "user.email=us@example.org"]


def git(d: pathlib.Path, *a: str, who: str = "Us") -> str:
    ident = ["-c", f"user.name={who}", "-c", f"user.email={who.lower()}@example.org"]
    r = subprocess.run(
        ["git", "-C", str(d), *ident, *a], capture_output=True, text=True
    )
    assert r.returncode == 0, r.stderr
    return r.stdout.strip()


def write(d: pathlib.Path, rel: str, text: str) -> None:
    (d / rel).parent.mkdir(parents=True, exist_ok=True)
    (d / rel).write_text(text)


class World:
    """origin (bare) + export checkout + private source tree + a stub sync that mirrors source into the export."""

    def __init__(self, tmp: pathlib.Path) -> None:
        self.origin, self.export, self.src = (
            tmp / "origin.git",
            tmp / "export",
            tmp / "src",
        )
        self.ben = tmp / "ben"
        subprocess.run(
            ["git", "init", "-q", "--bare", "-b", "main", str(self.origin)], check=True
        )
        self.src.mkdir()
        write(self.src, "a.txt", "one\n")
        write(self.src, "docs/b.md", "bee\n")
        subprocess.run(
            ["git", "clone", "-q", str(self.origin), str(self.export)],
            check=True,
            capture_output=True,
        )
        git(self.export, "config", "user.name", "Us")
        git(self.export, "config", "user.email", "us@example.org")
        self.mirror()
        git(self.export, "add", "-A")
        git(self.export, "commit", "-q", "-m", "first export")
        git(self.export, "push", "-q", "-u", "origin", "HEAD:main")
        subprocess.run(
            ["git", "clone", "-q", str(self.origin), str(self.ben)],
            check=True,
            capture_output=True,
        )
        self.sync = tmp / "sync.sh"
        self.sync.write_text(
            f'#!/bin/bash\nrsync -a --delete --exclude .git "{self.src}/" "$1/"\n'
        )

    def mirror(self) -> None:
        subprocess.run(
            [
                "rsync",
                "-a",
                "--delete",
                "--exclude",
                ".git",
                f"{self.src}/",
                f"{self.export}/",
            ],
            check=True,
        )

    def ben_commit(
        self, rel: str, text: str, msg: str, push: str = "HEAD:main"
    ) -> None:
        write(self.ben, rel, text)
        git(self.ben, "add", "-A")
        git(self.ben, "commit", "-q", "-m", msg, who="Ben")
        git(self.ben, "push", "-q", "origin", push)

    def pub(self, dry: bool = False, push: bool = True) -> tuple[bool, str]:
        return pub.run("export msg", self.export, sync=self.sync, push=push, dry=dry)


@pytest.fixture
def w(tmp_path: pathlib.Path, monkeypatch: pytest.MonkeyPatch) -> World:
    monkeypatch.setattr(watchd, "INBOX", tmp_path / "inbox.jsonl")
    return World(tmp_path)


def test_remote_change_absent_here_is_refused(w: World) -> None:
    w.ben_commit("new.txt", "from ben\n", "Add new.txt")
    before = git(w.export, "rev-list", "--count", "HEAD")
    ok, line = w.pub()
    assert not ok
    assert (
        "undo changes made on GitHub" in line
        and "Ben: Add new.txt" in line
        and "new.txt" in line
    )
    assert "./p pub take" in line and "another machine" in line
    # nothing committed; checkout sits at the remote state with the remote file intact
    assert git(w.export, "rev-list", "--count", "HEAD") == str(int(before) + 1)
    assert git(w.export, "rev-parse", "HEAD") == git(w.origin, "rev-parse", "main")
    assert (w.export / "new.txt").read_text() == "from ben\n"
    assert git(w.export, "status", "--porcelain") == ""
    assert watchd.INBOX.exists() and "undo changes" in watchd.INBOX.read_text()


def test_remote_edit_and_delete_are_refused(w: World) -> None:
    write(w.ben, "a.txt", "ben edit\n")
    (w.ben / "docs/b.md").unlink()
    git(w.ben, "add", "-A")
    git(w.ben, "commit", "-q", "-m", "edit and delete", who="Ben")
    git(w.ben, "push", "-q", "origin", "HEAD:main")
    ok, line = w.pub()
    assert not ok and "file a.txt" in line and "file docs/b.md" in line
    assert not (
        w.export / "docs/b.md"
    ).exists()  # restored to the remote state (deleted there)


def test_dry_run_reports_the_same_refusal(w: World) -> None:
    w.ben_commit("new.txt", "from ben\n", "Add new.txt")
    ok, line = w.pub(dry=True)
    assert not ok and "undo changes made on GitHub" in line
    assert git(w.export, "status", "--porcelain") == ""


def test_remote_change_already_present_here_passes(w: World) -> None:
    w.ben_commit("new.txt", "from ben\n", "Add new.txt")
    write(w.src, "new.txt", "from ben\n")  # the state after `pub take` and a merge here
    write(
        w.src, "a.txt", "two!!\n"
    )  # plus a change of our own, so there is something to commit
    ok, line = w.pub(push=True)
    assert ok, line
    assert git(w.origin, "log", "-1", "--format=%an %s", "main").startswith("Us ")
    assert git(w.origin, "show", "main:new.txt") == "from ben"
    assert git(w.origin, "show", "main:a.txt") == "two!!"


def test_remote_change_present_here_and_nothing_else_is_a_no_op(w: World) -> None:
    w.ben_commit("new.txt", "from ben\n", "Add new.txt")
    write(w.src, "new.txt", "from ben\n")
    ok, line = w.pub()
    assert ok and "nothing to commit" in line


def test_our_own_earlier_export_commits_do_not_trip_the_check(w: World) -> None:
    write(w.src, "a.txt", "two!!\n")
    assert w.pub()[0]
    write(w.src, "a.txt", "three!\n")
    ok, line = w.pub()
    assert ok, line


def test_remote_diverged_is_refused(w: World) -> None:
    write(w.src, "a.txt", "two!!\n")
    assert w.pub(push=False)[0]  # a local-only commit
    w.ben_commit("new.txt", "x\n", "Add new.txt")
    ok, line = w.pub()
    assert not ok and "diverged" in line


def test_fetch_failure_warns_and_continues(
    w: World, capsys: pytest.CaptureFixture[str]
) -> None:
    git(w.export, "remote", "set-url", "origin", str(w.origin) + "-gone")
    write(w.src, "a.txt", "two!!\n")
    ok, line = w.pub(push=False)
    assert ok and "committed" in line
    assert "git fetch failed" in capsys.readouterr().err


# ---- pub take ----


@pytest.fixture
def priv(tmp_path: pathlib.Path, w: World) -> pathlib.Path:
    d = tmp_path / "private"
    d.mkdir()
    subprocess.run(["git", "init", "-q", "-b", "main", str(d)], check=True)
    write(d, "a.txt", "one\n")
    write(d, "docs/b.md", "bee\n")
    git(d, "add", "-A")
    git(d, "commit", "-q", "-m", "base")
    return d


def make_pr(w: World, n: int, files: dict[str, str]) -> None:
    git(w.ben, "switch", "-q", "-c", f"pr{n}")
    for rel, text in files.items():
        write(w.ben, rel, text)
    git(w.ben, "add", "-A")
    git(w.ben, "commit", "-q", "-m", f"PR {n} change", who="Ben")
    git(w.ben, "push", "-q", "origin", f"HEAD:refs/pull/{n}/head")
    git(w.ben, "switch", "-q", "main")


def snapshot(d: pathlib.Path) -> tuple[str, str, str]:
    return (
        git(d, "rev-parse", "HEAD"),
        git(d, "status", "--porcelain"),
        git(d, "diff", "HEAD"),
    )


def test_take_keeps_author_and_lands_on_branch(w: World, priv: pathlib.Path) -> None:
    make_pr(w, 2, {"docs/new.md": "hello\n", "tools/x.sh": "echo hi\n"})
    write(
        priv, "a.txt", "uncommitted work\n"
    )  # a dirty main checkout is fine and stays as it is
    before = snapshot(priv)
    ok, text = pubtake.take(2, w.export, priv)
    assert ok, text
    assert (
        snapshot(priv) == before
    )  # HEAD, index and files of the main checkout untouched
    assert git(priv, "rev-parse", "--abbrev-ref", "HEAD") == "main"
    assert not (priv / "docs/new.md").exists()
    assert (
        git(priv, "log", "-1", "--format=%an <%ae>", "pr-2") == "Ben <ben@example.org>"
    )
    assert git(priv, "show", "pr-2:docs/new.md") == "hello"
    assert git(priv, "rev-parse", "main") == git(priv, "rev-parse", "pr-2~1")
    assert "git diff main...pr-2" in text
    assert (
        git(priv, "worktree", "list").count("\n") == 0
    )  # the temporary worktree is gone
    assert "WARNING" in text and "tools/x.sh" in text
    assert "docs/new.md" not in text.split("WARNING")[1]


def test_take_dry_run_applies_nothing(w: World, priv: pathlib.Path) -> None:
    make_pr(w, 3, {"docs/new.md": "hello\n"})
    ok, text = pubtake.take(3, w.export, priv, dry=True)
    assert ok and "Ben <ben@example.org>" in text and "dry run" in text
    assert git(priv, "rev-parse", "--abbrev-ref", "HEAD") == "main"
    assert git(priv, "branch", "--list", "pr-3") == ""
    assert not (priv / "docs/new.md").exists()


def test_take_aborts_cleanly_on_conflict(w: World, priv: pathlib.Path) -> None:
    make_pr(w, 4, {"a.txt": "ben's version\n"})
    write(
        priv, "a.txt", "our different version\n"
    )  # the private copy diverged (e.g. a rewritten file)
    git(priv, "commit", "-q", "-am", "ours")
    write(priv, "docs/b.md", "dirty\n")
    before = snapshot(priv)
    ok, text = pubtake.take(4, w.export, priv)
    assert not ok and "did not apply: a.txt" in text and "by hand" in text
    assert snapshot(priv) == before
    assert git(priv, "branch", "--list", "pr-4") == ""
    assert git(priv, "worktree", "list").count("\n") == 0
    assert (priv / "a.txt").read_text() == "our different version\n"


def test_take_refuses_existing_branch(w: World, priv: pathlib.Path) -> None:
    make_pr(w, 5, {"docs/new.md": "hello\n"})
    git(priv, "branch", "pr-5")
    ok, text = pubtake.take(5, w.export, priv)
    assert not ok and "already exists" in text


def test_take_missing_pr_is_a_plain_failure(w: World, priv: pathlib.Path) -> None:
    ok, text = pubtake.take(99, w.export, priv)
    assert not ok and "cannot fetch" in text


@pytest.mark.parametrize(
    "files,expect",
    [
        (["p", "docs/x.md"], ["p"]),
        (
            ["tools/hooks/pre-commit", ".github/workflows/ci.yml", "skills/a/SKILL.md"],
            3,
        ),
        (
            ["AGENTS.md", "tests/conftest.py", "tests/test_a.py", "x/run.sh"],
            ["AGENTS.md", "tests/conftest.py", "x/run.sh"],
        ),
        (["README.md", "principia/lit.py", "work/a.md"], []),
    ],
)
def test_sensitive_paths(files: list[str], expect: list[str] | int) -> None:
    got = pubtake.sensitive(files)
    assert (len(got) == expect) if isinstance(expect, int) else got == expect
