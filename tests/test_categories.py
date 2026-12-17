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
