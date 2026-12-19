"""litkit stays a standalone toolkit: no imports of principia outside principia.litkit, and every module imports from a bare copy."""
import ast
import shutil
import subprocess
import sys
from pathlib import Path

LITKIT = Path(__file__).resolve().parent.parent / "principia" / "litkit"
MODULES = sorted(p.stem for p in LITKIT.glob("*.py") if p.stem != "__init__")


def _bad_imports(path):
    bad = []
    for n in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
        if isinstance(n, ast.Import):
            bad += [a.name for a in n.names if a.name == "principia" or (a.name.startswith("principia.") and not a.name.startswith("principia.litkit"))]
        elif isinstance(n, ast.ImportFrom) and n.level == 0 and n.module:
            if n.module == "principia":
                bad += [f"principia.{a.name}" for a in n.names if a.name != "litkit"]
            elif n.module.startswith("principia.") and not n.module.startswith("principia.litkit"):
                bad.append(n.module)
    return bad


def test_no_principia_imports_outside_litkit():
    assert MODULES
    for p in LITKIT.glob("*.py"):
        assert not _bad_imports(p), (p.name, _bad_imports(p))


def test_boundary_checker_catches_violations(tmp_path):
    f = tmp_path / "x.py"
    f.write_text("from principia import flags\nimport principia.paths\nfrom principia.litkit import idents\n")
    assert _bad_imports(f) == ["principia.flags", "principia.paths"]


def test_modules_import_from_litkit_copy_alone(tmp_path):
    root = tmp_path / "work" / "principia"
    root.mkdir(parents=True)
    (root / "__init__.py").write_text("")
    shutil.copytree(LITKIT, root / "litkit", ignore=shutil.ignore_patterns("__pycache__"))
    for m in MODULES:
        r = subprocess.run([sys.executable, "-I", "-c", f"import sys; sys.path.insert(0, {str(tmp_path / 'work')!r}); import principia.litkit.{m}"],
                           capture_output=True, text=True, cwd=tmp_path)
        assert r.returncode == 0, (m, r.stderr[-400:])
        assert "principia.flags" not in r.stdout


def test_old_paths_are_aliases():
    from principia import credibility, idents, qparse, textfold, unified_export
    from principia.litkit import credibility as c2, idents as i2, jsonschema_lite, qparse as q2, textfold as t2
    assert (credibility, idents, qparse, textfold) == (c2, i2, q2, t2)
    assert unified_export.validate is jsonschema_lite.validate
    assert unified_export.validate({"a": 1}, {"type": "object", "required": ["b"]}) == ["$: missing b"]
