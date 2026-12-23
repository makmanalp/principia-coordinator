"""Files whose change can move the search/ranking eval: the import closure of the search entry modules, plus tests/eval/ and tools/lit_eval.py.

The pre-commit hook runs `lit_eval --check --quick` when a staged file is in this set, so the list can not drift from the code
(a hand-written regex missed principia/litkit/ and intent.py). Stdlib only; imports are read with ast, lazy (in-function)
imports included.

  python3 tools/search_deps.py              print the trigger files, one per line (packages as `dir/`)
  python3 tools/search_deps.py --match F..  exit 0 if any F is in the set, else 1 (what the hook calls)
"""

import ast
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PKG = "principia"
ENTRIES = ("lit", "unified", "corpus", "prior_sweep", "internal_prior")
EXTRA_DIRS = ("tests/eval/", "tools/lit_eval.py", "docs/ROSETTA.md")  # ROSETTA: its Search: lines feed query expansion (rosetta.py)


def _module_file(mod: str) -> Path | None:
    """principia.x.y -> the file of that module (package: its __init__.py), or None when it isn't ours."""
    parts = mod.split(".")
    if parts[0] != PKG:
        return None
    base = ROOT.joinpath(*parts)
    if (base / "__init__.py").exists():
        return base / "__init__.py"
    f = base.with_suffix(".py")
    return f if f.exists() else None


def _imports(path: Path) -> set[str]:
    """Dotted names of principia modules imported anywhere in `path` (top level or inside functions)."""
    tree = ast.parse(path.read_text(encoding="utf-8"))
    pkg_parts = path.relative_to(ROOT).with_suffix("").parts
    if path.name != "__init__.py":
        pkg_parts = pkg_parts[:-1]
    out: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            out.update(a.name for a in node.names)
        elif isinstance(node, ast.ImportFrom):
            if node.level:
                base = list(pkg_parts[: len(pkg_parts) - (node.level - 1)])
                mod = ".".join(base + ([node.module] if node.module else []))
            else:
                mod = node.module or ""
            out.add(mod)
            out.update(
                f"{mod}.{a.name}" for a in node.names
            )  # `from principia import x` may name a submodule
    return {m for m in out if m == PKG or m.startswith(PKG + ".")}


def closure() -> set[str]:
    """Repo-relative paths: every module file reached from ENTRIES (a package contributes its whole directory as `dir/`)."""
    seen: set[Path] = set()
    todo = [f for e in ENTRIES if (f := _module_file(f"{PKG}.{e}"))]
    while todo:
        f = todo.pop()
        if f in seen:
            continue
        seen.add(f)
        # importing principia.a.b runs principia/__init__.py and principia/a/__init__.py too
        for mod in _imports(f):
            parts = mod.split(".")
            for i in range(2, len(parts) + 1):
                if (g := _module_file(".".join(parts[:i]))) and g not in seen:
                    todo.append(g)
    out: set[str] = set()
    for f in seen:
        rel = f.relative_to(ROOT).as_posix()
        if f.name == "__init__.py" and f.parent != ROOT / PKG:
            out.add(
                f.parent.relative_to(ROOT).as_posix() + "/"
            )  # a package: any file in it
        elif f.name != "__init__.py":
            out.add(rel)
    return out | set(EXTRA_DIRS)


def matches(path: str, trigger: set[str] | None = None) -> bool:
    trig = closure() if trigger is None else trigger
    return any(path == t or (t.endswith("/") and path.startswith(t)) for t in trig)


def main(argv: list[str]) -> int:
    if argv[:1] == ["--match"]:
        trig = closure()
        return 0 if any(matches(p, trig) for p in argv[1:]) else 1
    print("\n".join(sorted(closure())))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
