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
