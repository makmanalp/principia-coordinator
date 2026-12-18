"""Every test file must be listed in CATEGORIES in tests/conftest.py (one line per new file)."""
import pathlib

from conftest import FILE_CATEGORY


def test_every_test_file_has_a_category():
    here = pathlib.Path(__file__).parent
    missing = sorted(p.stem for p in here.glob("test_*.py") if p.stem not in FILE_CATEGORY)
    assert not missing, f"add these to CATEGORIES in tests/conftest.py: {missing}"


def test_slow_entries_point_at_real_files():
    here = pathlib.Path(__file__).parent
    bad = [s for s in __import__("conftest").SLOW if not (here / s.split("::")[0]).exists()]
    assert not bad, bad


def test_exported_principia_env_is_isolated():
    """Regression (#317): a shell exporting PRINCIPIA_UNIFIED_DB / PRINCIPIA_CONFIG broke the suite. A child pytest with
    bad values exported must see none of them inside a test (the autouse fixture in conftest clears them)."""
    import os, subprocess, sys, tempfile
    root = pathlib.Path(__file__).resolve().parent
    env = dict(os.environ, PRINCIPIA_UNIFIED_DB="/nonexistent/u.sqlite", PRINCIPIA_CONFIG="/nonexistent/p.toml", PRINCIPIA_WORKER="x")
    probe = ("import os\n"
             "def test_clean():\n"
             "    left = [k for k in ('PRINCIPIA_UNIFIED_DB', 'PRINCIPIA_CONFIG', 'PRINCIPIA_WORKER') if k in os.environ]\n"
             "    assert not left, left\n")
    with tempfile.TemporaryDirectory() as d:
        pathlib.Path(d, "test_probe.py").write_text(probe)
        pathlib.Path(d, "conftest.py").write_text(
            "import importlib.util\n"
            f"s = importlib.util.spec_from_file_location('real_conftest', {str(root / 'conftest.py')!r})\n"
            "m = importlib.util.module_from_spec(s); s.loader.exec_module(m)\n"
            "_clean_principia_env = m._clean_principia_env\n")
        r = subprocess.run([sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider", d],
                           env=env, capture_output=True, text=True, timeout=120)
    assert r.returncode == 0, r.stdout[-800:] + r.stderr[-400:]
