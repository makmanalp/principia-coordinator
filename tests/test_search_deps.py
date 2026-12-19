"""The eval-gate trigger set (tools/search_deps.py) covers every module the search path really imports, and the hook uses it."""

import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import search_deps  # noqa: E402

REPO = Path(__file__).resolve().parents[1]
ENTRIES = ("lit", "unified", "corpus", "prior_sweep", "internal_prior")


def test_every_module_the_search_path_loads_is_a_trigger() -> None:
    """Runtime truth (sys.modules after importing the entries), independent of the ast walk."""
    code = (
        f"import sys, json, importlib; sys.path.insert(0, {str(REPO)!r})\n"
        f"for e in {ENTRIES!r}: importlib.import_module('principia.' + e)\n"
        "print(json.dumps([m.__file__ for n, m in sorted(sys.modules.items()) if n.startswith('principia') and getattr(m, '__file__', None)]))\n"
    )
    r = subprocess.run(
        [sys.executable, "-I", "-c", code],
        cwd=REPO,
        capture_output=True,
        text=True,
        timeout=120,
        env={"PYTHONPATH": str(REPO)},
    )
    assert r.returncode == 0, r.stderr
    trig = search_deps.closure()
    missing = []
    for f in json.loads(r.stdout.splitlines()[-1]):
        rel = Path(f).resolve().relative_to(REPO).as_posix()
        if rel != "principia/__init__.py" and not search_deps.matches(rel, trig):
            missing.append(rel)
    assert not missing, (
        f"search path imports modules the eval gate would not trigger on: {missing}"
    )


def test_the_files_the_old_regex_missed_are_triggers() -> None:
    for f in (
        "principia/litkit/qparse.py",
        "principia/litkit/curie.py",
        "principia/intent.py",
        "principia/numtok.py",
        "principia/jargon.py",
        "principia/cards.py",
        "principia/card_lane.py",
        "tests/eval/lit_queries.jsonl",
        "tools/lit_eval.py",
    ):
        assert search_deps.matches(f), f
    assert not search_deps.matches("principia/backlog.py")
    assert not search_deps.matches("docs/PRIMER.md")


def test_lazy_and_relative_imports_are_followed(tmp_path: Path) -> None:
    p = tmp_path / "principia" / "sub"
    p.mkdir(parents=True)
    f = p / "m.py"
    f.write_text(
        "from . import n\ndef g():\n    from principia import flags\n    import principia.paths\n"
    )
    mods = _imports_at(f, tmp_path)
    assert {"principia.sub.n", "principia.flags", "principia.paths"} <= mods


def _imports_at(f: Path, root: Path) -> set[str]:
    old = search_deps.ROOT
    search_deps.ROOT = root
    try:
        return search_deps._imports(f)
    finally:
        search_deps.ROOT = old


def test_hook_uses_the_derived_set_not_a_hand_list() -> None:
    hook = (REPO / "tools/hooks/pre-commit").read_text()
    assert "tools/search_deps.py --match" in hook
    assert "bm25f" not in hook
