"""The pre-commit hook's Python rules: ruff check on every staged .py; new files also need ruff format, annotations and ty."""
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parents[1]
HOOK = REPO / "tools/hooks/pre-commit"
BIN = next((d for d in (Path(os.environ.get("PRINCIPIA_LINT_BIN", "/nonexistent")), REPO / ".venv/bin", Path(sys.executable).parent,
                        Path(shutil.which("ruff") or "/nonexistent").parent)
            if (d / "ruff").exists() and (d / "ty").exists()), None)
pytestmark = pytest.mark.skipif(BIN is None, reason="ruff and ty not installed (uv sync)")

UNTYPED = "def f(x):\n    return x\n"
TYPED = "def f(x: int) -> int:\n    return x\n"


def _env():
    return {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}


def _git(d, *a):
    subprocess.run(["git", "-C", str(d), *a], check=True, capture_output=True, env=_env())


def _hook(d):
    env = _env()
    env["PRINCIPIA_LINT_BIN"] = str(BIN)
    return subprocess.run(["bash", str(HOOK)], cwd=d, env=env, capture_output=True, text=True, timeout=120)


@pytest.fixture
def repo(tmp_path):
    d = tmp_path / "r"
    d.mkdir()
    _git(d, "init", "-q")
    _git(d, "config", "user.email", "t@example.com")
    _git(d, "config", "user.name", "t")
    (d / "old.py").write_text(UNTYPED)  # an existing untyped file, committed before the rule
    _git(d, "add", "old.py")
    _git(d, "commit", "-q", "-m", "init", "--no-verify")
    return d


def test_new_untyped_file_is_refused(repo):
    (repo / "new.py").write_text(UNTYPED)
    _git(repo, "add", "new.py")
    r = _hook(repo)
    assert r.returncode == 1 and "annotations" in r.stderr


def test_new_typed_formatted_file_passes(repo):
    (repo / "new.py").write_text(TYPED)
    _git(repo, "add", "new.py")
    r = _hook(repo)
    assert r.returncode == 0, r.stderr


def test_new_unformatted_file_is_refused(repo):
    (repo / "new.py").write_text("def f(x: int) -> int:\n  return  x\n")
    _git(repo, "add", "new.py")
    r = _hook(repo)
    assert r.returncode == 1 and "ruff-formatted" in r.stderr


def test_new_file_with_type_error_is_refused(repo):
    (repo / "new.py").write_text('def f(x: int) -> int:\n    return x\n\n\ny: int = f("a")\n')
    _git(repo, "add", "new.py")
    r = _hook(repo)
    assert r.returncode == 1 and "ty check failed" in r.stderr


def test_edited_old_untyped_file_passes(repo):
    (repo / "old.py").write_text(UNTYPED + "\n\ndef g(y):\n    return y\n")
    _git(repo, "add", "old.py")
    r = _hook(repo)
    assert r.returncode == 0, r.stderr


def test_edited_old_file_with_a_ruff_error_is_refused(repo):
    (repo / "old.py").write_text("import os\n" + UNTYPED + "undefined_name\n")
    _git(repo, "add", "old.py")
    assert _hook(repo).returncode == 1


def test_merge_in_a_sparse_checkout_skips_files_that_are_not_on_disk(repo):
    """#585: a merge stages files outside a sparse checkout; ruff and ty failed on them ("No such file")."""
    _git(repo, "checkout", "-q", "-b", "side")
    (repo / "out").mkdir()
    (repo / "out" / "new.py").write_text(TYPED)
    _git(repo, "add", "out/new.py")
    _git(repo, "commit", "-q", "-m", "side", "--no-verify")
    _git(repo, "checkout", "-q", "-")
    (repo / "in").mkdir()
    (repo / "in" / "keep.py").write_text(TYPED)
    _git(repo, "add", "in/keep.py")
    _git(repo, "commit", "-q", "-m", "main", "--no-verify")
    _git(repo, "sparse-checkout", "set", "in")
    _git(repo, "merge", "-q", "--no-ff", "--no-commit", "side")
    assert not (repo / "out" / "new.py").exists()
    r = _hook(repo)
    assert r.returncode == 0, r.stderr


def test_missing_tools_fail_with_a_fix(repo):
    (repo / "new.py").write_text(UNTYPED)
    _git(repo, "add", "new.py")
    env = _env()
    env["PATH"] = "/usr/bin:/bin"  # no uv-installed ruff here
    env.pop("PRINCIPIA_LINT_BIN", None)
    r = subprocess.run(["bash", str(HOOK)], cwd=repo, env=env, capture_output=True, text=True, timeout=120)
    assert r.returncode == 1 and "run uv sync" in r.stderr
    env["PRINCIPIA_SKIP_HOOKS"] = "1"  # the escape hatch still works
    r = subprocess.run(["bash", str(HOOK)], cwd=repo, env=env, capture_output=True, text=True, timeout=120)
    assert r.returncode == 0
