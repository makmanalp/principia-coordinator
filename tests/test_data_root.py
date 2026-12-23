"""Local data resolves through principia/paths.py: a worktree reads the main checkout's gitignored data (#367)."""
import json  # noqa: F401
import os
import pathlib
import shutil
import subprocess
import sys

import pytest

from principia import corpus, paths

REPO = pathlib.Path(paths.ROOT)


def _git(cwd, *a):
    subprocess.run(["git", "-c", "user.email=t@t", "-c", "user.name=t", *a], cwd=cwd, check=True, capture_output=True)


@pytest.fixture
def worktree(tmp_path):
    """A real main checkout (just paths.py + flags.py) with a linked git worktree of it; -> (main, worktree)."""
    main = tmp_path / "main"
    (main / "principia").mkdir(parents=True)
    for f in ("__init__.py", "paths.py", "flags.py"):
        shutil.copy(REPO / "principia" / f, main / "principia" / f)
    _git(main, "init", "-q", "-b", "main")
    _git(main, "add", "-A")
    _git(main, "commit", "-q", "-m", "x")
    wt = tmp_path / "wt"
    _git(main, "worktree", "add", "-q", "-b", "w", str(wt))
    return main, wt


def _run(cwd, code, **env):
    e = {k: v for k, v in os.environ.items() if not k.startswith(("PRINCIPIA_", "GIT_"))}
    e.update(env)
    r = subprocess.run([sys.executable, "-I", "-c", "import sys; sys.path.insert(0, '.')\n" + code], cwd=cwd, env=e,
                       capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    return r.stdout.strip(), r.stderr


def test_worktree_reads_main_data_but_keeps_tracked_files_local(worktree):
    main, wt = worktree
    out, _ = _run(wt, "from principia import paths as p; print(p.data_root()); print(p.LOG); "
                      "print(p.data_path('notes_cache', quiet=True)); print(p.data_path('config', quiet=True))")
    root, log, notes, cfg = [pathlib.Path(x).resolve() for x in out.split("\n")]
    assert root == main.resolve()
    assert log == (wt / "log").resolve()                       # tracked / per-checkout: this checkout
    assert notes == (main / "log" / "notes_cache").resolve()    # local data: the main checkout
    assert cfg == (main / "principia.toml").resolve()


def test_main_checkout_is_its_own_data_root(worktree):
    main, _ = worktree
    out, _ = _run(main, "from principia import paths as p; print(p.main_checkout()); print(p.data_root())")
    assert out.split("\n")[0] == "None"
    assert pathlib.Path(out.split("\n")[1]).resolve() == main.resolve()


def test_env_data_root_and_per_file_override(worktree, tmp_path):
    _, wt = worktree
    other = tmp_path / "elsewhere"
    out, _ = _run(wt, "from principia import paths as p; print(p.data_path('unified_db', quiet=True)); print(p.data_path('notes_cache', quiet=True))",
                  PRINCIPIA_DATA_ROOT=str(other), PRINCIPIA_NOTES_CACHE="/x/notes")
    a, b = out.split("\n")
    assert pathlib.Path(a) == other / "work" / "corpus" / "unified.sqlite"
    assert b == "/x/notes"                                      # the specific variable beats the data root


def test_missing_registered_file_is_said_once_with_its_path(tmp_path, monkeypatch, capsys):
    monkeypatch.setenv("PRINCIPIA_DATA_ROOT", str(tmp_path))
    paths._SAID.clear()
    p = paths.data_path("unified_db")
    paths.data_path("unified_db")
    err = capsys.readouterr().err
    assert err.count("not found") == 1 and str(p) in err and "unified_db" in err
    paths.data_path("fts")                                       # optional entries stay quiet
    paths.data_path("unified_db", quiet=True)
    assert capsys.readouterr().err == ""


def test_sparse_entries_prefer_this_checkouts_file(tmp_path, monkeypatch):
    monkeypatch.delenv("PRINCIPIA_CORPUS_INDEX")  # the suite points it at a nonexistent file
    monkeypatch.setenv("PRINCIPIA_DATA_ROOT", str(tmp_path))
    (tmp_path / "work" / "corpus").mkdir(parents=True)
    (tmp_path / "work" / "corpus" / "INDEX.jsonl").write_text("{}\n")
    own = paths.ROOT / "work" / "corpus" / "INDEX.jsonl"
    want = own if own.exists() else tmp_path / "work" / "corpus" / "INDEX.jsonl"
    assert paths.data_path("index", quiet=True) == want
    monkeypatch.setenv("PRINCIPIA_CORPUS_INDEX", "/t/INDEX.jsonl")
    assert paths.data_path("index", quiet=True) == pathlib.Path("/t/INDEX.jsonl")


def test_partial_local_library_does_not_flip_the_library(tmp_path, monkeypatch):
    """The 19 Dec skew: a worktree with one stray text.txt used its own near-empty library (scores moved, no message).
    The library is local data: always the data root's, whatever this checkout holds."""
    monkeypatch.setenv("PRINCIPIA_DATA_ROOT", str(tmp_path))
    (tmp_path / "work" / "library" / "k").mkdir(parents=True)
    assert corpus.library_dir() == tmp_path / "work" / "library"
    monkeypatch.setenv("PRINCIPIA_CORPUS_LIBRARY", "/lib")
    assert corpus.library_dir() == pathlib.Path("/lib")


def test_under_shared_data(tmp_path, monkeypatch):
    assert not paths.under_shared_data(tmp_path / "x")          # data root == this checkout in the suite? only with an override
    monkeypatch.setenv("PRINCIPIA_DATA_ROOT", str(tmp_path))
    assert paths.under_shared_data(tmp_path / "work" / "corpus" / "unified.sqlite")
    assert not paths.under_shared_data("/somewhere/else.sqlite")


def test_stale_notes_never_rewrite_the_shared_index(tmp_path, monkeypatch):
    """A worktree whose notes cache differs from the shared index must not rebuild the main checkout's index."""
    from principia import internal_prior as ip, unified
    db = tmp_path / "work" / "corpus" / "unified.sqlite"
    db.parent.mkdir(parents=True)
    monkeypatch.delenv("PRINCIPIA_CORPUS_INDEX")
    monkeypatch.setenv("PRINCIPIA_DATA_ROOT", str(tmp_path))
    monkeypatch.setattr(unified, "available", lambda p=None: True)
    monkeypatch.setattr(unified, "notes_stale", lambda *a, **k: True)
    monkeypatch.setattr(unified, "build", lambda *a, **k: pytest.fail("rebuilt the shared index"))
    monkeypatch.setattr(unified, "Index", lambda p: "ix")
    msgs = []
    assert ip.unified_index(log=msgs.append) == "ix"
    assert any("not rebuilding" in m for m in msgs)


def test_fingerprint_rows_and_check_warning(tmp_path, monkeypatch):
    for k in ("PRINCIPIA_CORPUS_INDEX", "PRINCIPIA_NOTES_CACHE", "PRINCIPIA_INTERNAL_DB"):  # the suite isolates these
        monkeypatch.delenv(k)
    monkeypatch.setenv("PRINCIPIA_DATA_ROOT", str(tmp_path))
    (tmp_path / "log" / "notes_cache").mkdir(parents=True)
    (tmp_path / "log" / "notes_cache" / "a.md").write_text("x")
    rows = {r["name"]: r for r in paths.data_fingerprint()}
    assert rows["notes_cache"]["exists"] and rows["notes_cache"]["records"] == 1
    assert not rows["unified_db"]["exists"] and rows["config"]["records"] is None   # the config is never read
    sys.path.insert(0, str(REPO / "tools"))
    import lit_eval
    ws = lit_eval.fingerprint_warnings([dict(name="unified_db", how="env", path="/elsewhere/u.sqlite", exists=True, same_as_main=False),
                                        dict(name="notes_cache", how="data-root", path="/m/n", exists=False, same_as_main=None),
                                        dict(name="fts", how="data-root", path="/m/f", exists=False, same_as_main=None)])
    assert len(ws) == 2 and "unified_db is not the main checkout's" in ws[0] and "notes_cache not found at /m/n" in ws[1]
    assert "unified_db" in lit_eval.fingerprint_text(paths.data_fingerprint())
    assert lit_eval.report_check(dict(regressed=[], improved=[], new=[], unmeasured=[], skipped=0), 0,
                                 [dict(name="unified_db", how="env", path="/e", exists=True, same_as_main=False)]) == 0


def test_suite_never_sees_the_real_data_root(tmp_path):
    """19 Dec: test_lean (patching only paths.LOG) overwrote the main checkout's real lean index through the data root.
    Every test gets a private data root (tests/conftest.py), so no cache or index path can reach real data."""
    for name in paths.REGISTRY:
        if paths.REGISTRY[name][2] != "sparse":  # sparse entries (index, cards, viz_ideas) resolve to this checkout's tracked files by design
            assert str(paths.data_path(name, quiet=True)).startswith(str(tmp_path)), name


def test_eval_pins_untouched_tracked_data_to_mains_working_copy(worktree):
    """#530: main's INDEX.jsonl had 92 uncommitted records (refresh output) a worktree's checkout lacked, so the quick eval
    in a worktree reported two false regressions. Untouched by the branch: read main's copy; edited: keep it, warn."""
    main, wt = worktree
    rel = pathlib.Path("work/corpus/INDEX.jsonl")
    (main / rel).parent.mkdir(parents=True)
    (main / rel).write_text("a\n")
    _git(main, "add", "-A")
    _git(main, "commit", "-q", "-m", "index")
    _git(wt, "merge", "-q", "--ff-only", "main")
    code = ("from principia import paths as p; print(p.pin_to_main()); print(p.data_path('index', quiet=True).read_text(), end='')")
    out, _ = _run(wt, code)
    assert out.split("\n")[0] == "[]"
    (main / rel).write_text("a\nnew uncommitted record\n")
    out, _ = _run(wt, code)
    assert "using main's copy" in out and out.endswith("new uncommitted record"), out
    (wt / rel).write_text("a\nbranch edit\n")
    out, _ = _run(wt, code)
    assert "NOT comparable" in out and out.endswith("branch edit"), out
