"""#586: `./p farmhand deploy` against local bare repos (no network, no real site tests)."""

import pathlib
import subprocess

import pytest

from principia import farmhand_deploy as fd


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
    """private repo (site/), bare origin with gh-pages, the export checkout, and a second clone ("Ben") for foreign commits."""

    def __init__(self, tmp: pathlib.Path) -> None:
        self.origin, self.export, self.root, self.ben = (
            tmp / "o.git",
            tmp / "export",
            tmp / "priv",
            tmp / "ben",
        )
        subprocess.run(
            ["git", "init", "-q", "--bare", "-b", "gh-pages", str(self.origin)],
            check=True,
        )
        subprocess.run(
            ["git", "clone", "-q", str(self.origin), str(self.export)],
            check=True,
            capture_output=True,
        )
        git(self.export, "config", "user.name", "Coord")
        git(self.export, "config", "user.email", "coord@example.org")
        for f, t in (
            ("CNAME", "farmhand.example\n"),
            (".nojekyll", ""),
            ("README.md", "pages readme\n"),
            ("app.js", "old\n"),
            ("gone.js", "x\n"),
        ):
            write(self.export, f, t)
        git(self.export, "add", "-A")
        git(self.export, "commit", "-q", "-m", "hand deploy", who="Coord")
        git(self.export, "push", "-q", "-u", "origin", "HEAD:gh-pages")
        subprocess.run(["git", "init", "-q", "-b", "main", str(self.root)], check=True)
        write(self.root, "site/app.js", "new\n")
        write(self.root, "site/index.html", "<html>page</html>\n")
        write(self.root, "site/README.md", "private doc, never shipped\n")
        write(
            self.root,
            "site/config.js",
            'export const DB_URL = "https://huggingface.co/datasets/principia-math/collatz-knowledge-graph/resolve/main/x";\n',
        )
        git(self.root, "add", "-A")
        git(self.root, "commit", "-q", "-m", "site")
        self.live: dict[str, bytes] = {}

    def fetch(self, url: str) -> bytes | None:
        return self.live.get(url)

    def deploy(self, **kw: object) -> tuple[int, str]:
        kw.setdefault("tests", lambda root: (True, "5 passed"))
        kw.setdefault("fetch", self.fetch)
        kw.setdefault("poll_budget_s", 0)
        code, lines = fd.deploy(
            self.root, self.export, live="https://live.example", **kw
        )  # type: ignore[arg-type]
        return code, "\n".join(lines)

    def remote_files(self) -> list[str]:
        git(self.export, "fetch", "-q", "origin", "gh-pages")
        return git(
            self.export, "ls-tree", "-r", "--name-only", "origin/gh-pages"
        ).splitlines()


@pytest.fixture
def w(tmp_path: pathlib.Path) -> World:
    return World(tmp_path)


def test_dry_run_lists_files_and_pushes_nothing(w: World) -> None:
    tip = git(w.origin, "rev-parse", "gh-pages")
    code, out = w.deploy(dry_run=True)
    assert (
        code == 0
        and "dry run" in out
        and "M\tapp.js" in out
        and "D\tgone.js" in out
        and "A\tindex.html" in out
    )
    assert git(w.origin, "rev-parse", "gh-pages") == tip
    assert (
        git(w.export, "worktree", "list").count("\n") == 0
    )  # the temporary worktree is gone


def test_deploy_keeps_cname_readme_nojekyll_and_reuses_author_and_names_head(
    w: World,
) -> None:
    code, out = w.deploy()
    assert code == 0 and "pushed" in out and "5 passed" in out
    files = w.remote_files()
    assert {"CNAME", ".nojekyll", "README.md", "app.js", "index.html"} <= set(files)
    assert "gone.js" not in files
    assert (
        git(w.export, "show", "origin/gh-pages:README.md") == "pages readme"
    )  # site/README.md not shipped
    assert (
        git(w.export, "log", "-1", "--format=%an <%ae>", "origin/gh-pages")
        == "Coord <coord@example.org>"
    )
    head = git(w.root, "rev-parse", "HEAD")
    body = git(w.export, "log", "-1", "--format=%B", "origin/gh-pages")
    assert head[:10] in body and f"{fd.TRAILER} {head}" in body


def test_live_check_reports_served_and_stale(w: World) -> None:
    w.live["https://live.example/app.js"] = b"new\n"
    code, out = w.deploy()
    assert code == 0 and "serves the new app.js" in out
    write(w.root, "site/app.js", "newer\n")
    git(w.root, "commit", "-q", "-am", "again")
    code, out = w.deploy()  # live still holds the previous bytes
    assert code == 0 and "still serves the old app.js" in out


def test_second_deploy_of_the_same_site_is_a_no_op(w: World) -> None:
    assert w.deploy()[0] == 0
    tip = git(w.origin, "rev-parse", "gh-pages")
    code, out = w.deploy()
    assert (
        code == 0
        and "nothing to deploy" in out
        and git(w.origin, "rev-parse", "gh-pages") == tip
    )


def test_refuses_uncommitted_or_untracked_site_changes(w: World) -> None:
    write(w.root, "site/app.js", "edited, not committed\n")
    code, out = w.deploy()
    assert code == 1 and "differs from HEAD" in out and "app.js" in out
    git(w.root, "checkout", "--", "site/app.js")
    write(w.root, "site/new.js", "untracked\n")
    code, out = w.deploy()
    assert code == 1 and "new.js" in out


def test_refuses_when_site_tests_fail(w: World) -> None:
    tip = git(w.origin, "rev-parse", "gh-pages")
    code, out = w.deploy(tests=lambda root: (False, "2 failed, 9 passed"))
    assert code == 1 and "site tests failed: 2 failed, 9 passed" in out
    assert git(w.origin, "rev-parse", "gh-pages") == tip


def test_refuses_a_foreign_commit_on_gh_pages_and_allows_it_on_request(
    w: World,
) -> None:
    assert w.deploy()[0] == 0  # our commit carries the trailer
    subprocess.run(
        ["git", "clone", "-q", "-b", "gh-pages", str(w.origin), str(w.ben)],
        check=True,
        capture_output=True,
    )
    write(w.ben, "about.html", "edited on GitHub\n")
    git(w.ben, "add", "-A")
    git(w.ben, "commit", "-q", "-m", "Edit about", who="Ben")
    git(w.ben, "push", "-q", "origin", "HEAD:gh-pages")
    write(w.root, "site/app.js", "next\n")
    git(w.root, "commit", "-q", "-am", "next")
    tip = git(w.origin, "rev-parse", "gh-pages")
    code, out = w.deploy()
    assert (
        code == 1
        and "did not make" in out
        and "Ben: Edit about" in out
        and "--allow-foreign" in out
    )
    assert git(w.origin, "rev-parse", "gh-pages") == tip
    code, _ = w.deploy(allow_foreign=True)
    assert code == 0 and git(w.origin, "rev-parse", "gh-pages") != tip


def test_legacy_hand_deploys_by_the_same_author_are_not_foreign(w: World) -> None:
    code, out = w.deploy(
        dry_run=True
    )  # the only gh-pages commit is a hand deploy without trailer, by the tip author
    assert code == 0 and "did not make" not in out


def test_poll_live_waits_until_the_new_bytes_appear(tmp_path: pathlib.Path) -> None:
    (tmp_path / "app.js").write_text("v2")
    seen: list[bytes | None] = [b"v1", None, b"v2"]
    waits: list[float] = []
    out = fd.poll_live(
        "https://x.example/",
        tmp_path,
        ["app.js"],
        lambda u: seen.pop(0),
        60,
        5,
        waits.append,
    )
    assert "serves the new app.js" in out and waits == [5, 5]


def test_last_author_accepts_a_commit_without_email(tmp_path: pathlib.Path) -> None:
    """30 Dec: the live gh-pages commits carry a name but an empty email, and the first real deploy was refused."""
    import os
    import subprocess

    repo = tmp_path / "r"
    env = {**os.environ, "GIT_AUTHOR_NAME": "Someone", "GIT_AUTHOR_EMAIL": "", "GIT_COMMITTER_NAME": "Someone",
           "GIT_COMMITTER_EMAIL": ""}
    subprocess.run(["git", "init", "-q", "-b", fd.BRANCH, str(repo)], check=True)
    subprocess.run(["git", "-C", str(repo), "commit", "-q", "--allow-empty", "-m", "x"], check=True, env=env)
    subprocess.run(["git", "-C", str(repo), "update-ref", f"refs/remotes/origin/{fd.BRANCH}", "HEAD"], check=True)
    assert fd.last_author(repo) == ("Someone", "")


def test_site_tests_use_the_checkout_venv(tmp_path: pathlib.Path) -> None:
    """30 Dec: ./p runs under a system python without pytest; the checkout's .venv interpreter has it."""
    (tmp_path / ".venv" / "bin").mkdir(parents=True)
    (tmp_path / ".venv" / "bin" / "python").write_text("")
    assert fd._python(tmp_path) == str(tmp_path / ".venv" / "bin" / "python")


def test_gate_refuses_without_node(
    tmp_path: pathlib.Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """31 Dec: the site tests skip without node and pytest exits 0, so the gate passed having tested nothing."""
    monkeypatch.setattr(fd.shutil, "which", lambda name: None)
    ok, msg = fd.run_tests(tmp_path)
    assert not ok and "node" in msg and "skipped" in msg


def test_gate_refuses_when_pytest_reports_skips(
    tmp_path: pathlib.Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(fd.shutil, "which", lambda name: "/usr/bin/node")
    done = subprocess.CompletedProcess(
        [], 0, stdout="70 passed, 3 skipped in 1.0s\n", stderr=""
    )
    monkeypatch.setattr(fd.subprocess, "run", lambda *a, **k: done)
    ok, msg = fd.run_tests(tmp_path)
    assert not ok and "skipped" in msg
    done.stdout = "71 passed in 1.0s\n"
    assert fd.run_tests(tmp_path)[0] is True


def test_deploy_refuses_when_the_page_reads_another_hf_repo_than_publish_config(
    w: World, monkeypatch: pytest.MonkeyPatch
) -> None:
    """An hf_repo override (env or principia.toml [publish]) with site/config.js unchanged would ship a page that reads the
    old dataset: refused before anything else, nothing pushed."""
    tip = git(w.origin, "rev-parse", "gh-pages")
    monkeypatch.setenv("PRINCIPIA_PUBLISH_HF_REPO", "someone/other-dataset")
    code, out = w.deploy()
    assert code == 1 and "someone/other-dataset" in out and "DB_URL" in out
    assert git(w.origin, "rev-parse", "gh-pages") == tip


def test_allow_no_node_runs_the_python_tests_and_says_so(
    tmp_path: pathlib.Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """31 Dec handover: a node-less server may deploy only when asked (--allow-no-node), and the line says what was skipped."""
    monkeypatch.setattr(fd.shutil, "which", lambda name: None)
    done = subprocess.CompletedProcess(
        [], 0, stdout="40 passed, 30 skipped in 1.0s\n", stderr=""
    )
    monkeypatch.setattr(fd.subprocess, "run", lambda *a, **k: done)
    assert fd.run_tests(tmp_path)[0] is False  # the default still refuses
    ok, msg = fd.run_tests(tmp_path, allow_no_node=True)
    assert ok and "no node" in msg and "--allow-no-node" in msg
    done.returncode, done.stdout = 1, "1 failed, 39 passed, 30 skipped\n"
    assert fd.run_tests(tmp_path, allow_no_node=True)[0] is False  # a real failure still fails


def test_main_passes_allow_no_node(
    tmp_path: pathlib.Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from principia import pub

    (tmp_path / ".git").mkdir()
    monkeypatch.setattr(pub, "export_dir", lambda d: str(tmp_path))
    seen: dict[str, object] = {}

    def fake_deploy(root: pathlib.Path, export: pathlib.Path, **kw: object):
        seen["tests"] = kw["tests"]
        return 0, ["ok"]

    monkeypatch.setattr(fd, "deploy", fake_deploy)
    monkeypatch.setattr(fd, "run_tests", lambda r, allow_no_node=False: (allow_no_node, ""))
    assert fd.main(["--allow-no-node"]) == 0
    assert seen["tests"](tmp_path) == (True, "")  # type: ignore[operator]
    assert fd.main([]) == 0
    assert seen["tests"](tmp_path) == (False, "")  # type: ignore[operator]
