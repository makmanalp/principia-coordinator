"""Tests for the predictor harness: reference == fast, Lean-form cross-checks, teeth of the counters."""

from __future__ import annotations

import os
import sys
import tempfile
from math import isqrt
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
os.environ.setdefault(
    "PH_CACHE", str(Path(tempfile.gettempdir()) / "predictor-harness-cache-test")
)
import core  # noqa: E402
import harness  # noqa: E402

D_WORLDS = (1, -1, 5, 7)


def test_labels_reference_equals_fast() -> None:
    for d in D_WORLDS:
        ref, cref = harness.labels(d, 1 << 14, reference=True)
        fast, cfast = harness.labels(d, 1 << 14)
        assert ref == fast and cref == cfast[: len(cref)], d


def test_known_cycles() -> None:
    assert harness.labels(-1, 1 << 12, True)[1] == [1, 5, 17]
    assert harness.labels(5, 1 << 12, True)[1][:6] == [1, 19, 5, 23, 187, 347]


def test_merge_reference_equals_fast() -> None:
    for d, k, r, s in ((1, 3, 5, 6), (-1, 2, 1, 3), (5, 3, 5, 6), (1, 1, 0, 1)):
        assert harness.merge_depths(
            d, k, r, s, 10, reference=True
        ) == harness.merge_depths(d, k, r, s, 10), d


def test_survivors_match_pairchain() -> None:
    """s_j from per-n merge depths equals Dingus149's relative-chain DP (independent method)."""
    pairchain = harness.load_rule(str(HERE.parent / "d149-pair-transfer" / "pairchain.py"))

    for d, k, r, s in ((-1, 2, 1, 3), (1, 1, 0, 1), (1, 3, 5, 6), (5, 3, 5, 6)):
        rel = pairchain.rel_of(
            pairchain.column_form(k, r, d), pairchain.column_form(k, s, d)
        )
        sr = pairchain.surv_rel(rel, 12, d)[0]
        md = harness.merge_depths(d, k, r, s, 12, reference=True)
        for j in range(1, 13):
            assert sr[j] == sum(1 for v in md[: 1 << j] if v > k + j), (d, k, r, s, j)


def test_column_norm_is_lean_norm() -> None:
    for d in D_WORLDS:
        for k in range(8):
            for r in range(1 << k):
                assert core.column_norm(k, r, d) == core.lean_norm(1 << k, r, d)


def _run(rule: str, **kw: Any) -> dict[str, Any]:
    mod = harness.load_rule(str(HERE / "rules" / rule))
    args: dict[str, Any] = {
        "d": 1,
        "label": "reach1",
        "k": 3,
        "r": 5,
        "s": 6,
        "logn": 14,
        "params": {},
    }
    args.update(kw)
    return harness.run_one(mod, **args)


def test_one_and_oracle() -> None:
    res = _run("one.py")
    assert res["errors_total"] == 0 and not res["oracle"] and res["distinct"]
    res = _run("oracle_f.py", d=-1)
    assert res["errors_total"] == 0 and res["oracle"]
    assert res["viol_total"] == sum(o.get("f10", 0) for o in res["octaves"]) > 0


def test_planted_has_teeth() -> None:
    res = _run("planted.py", logn=16)
    assert res["errors_total"] == isqrt((1 << 16) - 1)
    assert res["alpha"] is not None and abs(res["alpha"] - 0.5) < 0.05


def test_enforce_orients_and_injection_holds() -> None:
    res = _run("oracle_f.py", d=-1, enforce=True)
    assert res["viol_total"] == 0
    for o in res["octaves"]:
        if "f10" in o:
            assert (
                o["row_err"] >= o["f10"]
            )  # each true (1,0) row costs an error of an oriented g


def test_descent_fails_in_minus_one() -> None:
    assert _run("descent.py", d=-1)["octaves"][-1]["share"] > 0.5
    assert _run("descent.py", d=1)["octaves"][-1]["share"] < 0.05


def test_survivor_test_values() -> None:
    res = _run("one.py", d=-1, k=2, r=1, s=3, logn=16)
    sv = {x["j"]: x for x in res["survivors"]}
    assert abs(sv[12]["s_share"] - 0.8743) < 1e-4
    assert 0.38 < sv[14]["f_bad_over_surv"] < 0.45
    assert all(x["f_bad_outside_surv"] == 0 for x in res["survivors"])
