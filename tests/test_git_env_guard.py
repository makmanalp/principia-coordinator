"""The test session must not inherit git's hook environment (regression: 18 Dec pre-commit run made the repo bare)."""
import os
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]


def test_session_has_no_repo_local_git_vars():
    assert not [k for k in os.environ if k in ("GIT_DIR", "GIT_INDEX_FILE", "GIT_WORK_TREE", "GIT_OBJECT_DIRECTORY")]


def test_hook_unsets_git_env_before_tests():
    text = (REPO / "tools/hooks/pre-commit").read_text()
    assert text.index("unset $(git rev-parse --local-env-vars)") < text.index("-m pytest")


def test_git_tests_under_hook_env_leave_decoy_repo_alone(tmp_path):
    """Run the git-using tests the way the pre-commit hook did, with GIT_DIR/GIT_INDEX_FILE pointing at a decoy repo."""
    decoy = tmp_path / "decoy"
    subprocess.run(["git", "init", "-q", str(decoy)], check=True)
    cfg = decoy / ".git" / "config"
    before = cfg.read_text()
    env = dict(os.environ, GIT_DIR=str(decoy / ".git"), GIT_INDEX_FILE=str(decoy / ".git" / "index"), GIT_WORK_TREE=str(decoy))
    r = subprocess.run([sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider", "-p", "no:xdist",
                        "tests/test_fileio_locking.py::test_finish_commits_only_its_own_paths",
                        "tests/test_pubcheck.py::test_hook_blocks_staged_hit_however_it_got_there",
                        "tests/test_pubcheck.py::test_pub_identity_from_last_commit"],
                       cwd=REPO, env=env, capture_output=True, text=True, timeout=300)
    assert r.returncode == 0, r.stdout[-2000:] + r.stderr[-2000:]
    assert cfg.read_text() == before
    assert not (decoy / ".git" / "hooks" / "pubcheck.sh").exists()


def test_no_symlinks_tracked():
    # 19 Dec: a worker committed its worktree's .venv symlink; merging it replaced main's real .venv with a self-link
    import subprocess, pathlib
    root = pathlib.Path(__file__).resolve().parent.parent
    out = subprocess.run(["git", "-C", str(root), "ls-files", "-s"], capture_output=True, text=True).stdout
    links = [l.split("\t", 1)[1] for l in out.splitlines() if l.startswith("120000 ")]
    absolute = [f for f in links if subprocess.run(["git", "-C", str(root), "cat-file", "-p", f":{f}"], capture_output=True,
                                                   text=True).stdout.startswith("/")]
    assert not absolute, f"absolute symlinks are tracked (worktree links to main's data?): {absolute}"


def test_hook_refuses_staged_symlink(tmp_path):
    import os, subprocess, pathlib
    hook = pathlib.Path(__file__).resolve().parent.parent / "tools" / "hooks" / "pre-commit"
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_") and k != "PRINCIPIA_SKIP_HOOKS"}
    g = lambda *a: subprocess.run(["git", "-C", str(tmp_path), *a], capture_output=True, text=True, env=env)
    g("init", "-q"); (tmp_path / "real").mkdir(); os.symlink(tmp_path / "real", tmp_path / ".venv"); g("add", "-f", ".venv")
    r = subprocess.run(["bash", str(hook)], cwd=tmp_path, capture_output=True, text=True, env=env)
    assert r.returncode == 1 and "symlinks" in r.stderr
    g("rm", "-q", "--cached", ".venv"); os.remove(tmp_path / ".venv"); os.symlink("real", tmp_path / "rel"); g("add", "rel")
    assert subprocess.run(["bash", str(hook)], cwd=tmp_path, capture_output=True, text=True, env=env).returncode == 0


def test_worktree_symlink_dirs_are_ignored_as_links(tmp_path):
    # 19 Dec: '.venv/' (trailing slash) matched only directories, so the worktree's .venv LINK was committable.
    # Every worktree.symlinkDirectories entry must be ignored when it is a symlink.
    import json, os, subprocess, pathlib, shutil
    root = pathlib.Path(__file__).resolve().parent.parent
    cfg = root / ".claude" / "settings.local.json"
    dirs = json.loads(cfg.read_text()).get("worktree", {}).get("symlinkDirectories", []) if cfg.is_file() else []
    if not dirs:
        import pytest; pytest.skip("no symlinkDirectories configured here")
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    shutil.copy(root / ".gitignore", tmp_path / ".gitignore")
    subprocess.run(["git", "init", "-q", str(tmp_path)], check=True, env=env)
    (tmp_path / "target").mkdir()
    for d in dirs:
        (tmp_path / d).parent.mkdir(parents=True, exist_ok=True)
        os.symlink(tmp_path / "target", tmp_path / d)
    out = subprocess.run(["git", "-C", str(tmp_path), "status", "--porcelain", "--untracked-files=all"],
                         capture_output=True, text=True, env=env).stdout
    leaked = [l for l in out.splitlines() if not l.endswith(".gitignore") and "target" not in l]
    assert not leaked, f"symlinkDirectories entries not ignored as links (drop the trailing / in .gitignore): {leaked}"
