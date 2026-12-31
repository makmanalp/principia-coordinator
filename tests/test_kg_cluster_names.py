"""work/kg/build_data.py carry_names: cluster names follow their members between builds."""

import importlib.util
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent


def _carry() -> Any:
    path = ROOT / "work" / "kg" / "build_data.py"
    spec = importlib.util.spec_from_file_location("kg_build_data", path)
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.carry_names


def test_cluster_that_absorbed_others_keeps_its_name() -> None:
    """31 Dec counts: the ATG cluster kept 215 of 291 notes and took in 230 others (48% old ATG)."""
    oc = {f"a{i}": 2 for i in range(291)} | {f"b{i}": 0 for i in range(1600)}
    members = {
        1: [f"a{i}" for i in range(215)] + [f"b{i}" for i in range(230)],
        0: [f"a{i}" for i in range(215, 291)] + [f"b{i}" for i in range(230, 1600)],
    }
    atg = {"name": "ATG"}
    assert _carry()({2: atg}, oc, members) == {1: atg}


def test_small_cluster_swallowed_by_a_big_one_gives_no_name() -> None:
    oc = {f"a{i}": 5 for i in range(194)} | {f"b{i}": 0 for i in range(1600)}
    members = {0: [f"a{i}" for i in range(186)] + [f"b{i}" for i in range(1495)]}
    assert _carry()({5: {"name": "audits"}}, oc, members) == {}
