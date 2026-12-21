"""#448: svenullrich's tag-changing witness, built from the row description, must keep passing."""

import importlib.util
import pathlib

import pytest

SRC = (
    pathlib.Path(__file__).resolve().parents[1]
    / "work"
    / "p221-rank-table"
    / "ranks.py"
)


@pytest.mark.skipif(
    not SRC.exists(), reason="work/p221-rank-table/ranks.py is untracked: absent in git worktrees"
)
def test_witness() -> None:
    spec = importlib.util.spec_from_file_location("p221_ranks", SRC)
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    mod.witness()
