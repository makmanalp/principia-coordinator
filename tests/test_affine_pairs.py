"""./p affine pairs: pair-law caller census (Dingus106 pairdfs.c / Pandoro107 pair95.c in the package)."""
import json
import random

import pytest

from principia.affine import cli, pairs

S0, S1 = 52901429920393701682, 2 ** 31 * 3 ** 23        # B17 record 95 line k = 3w, source clock 31
PAN_CROSSED = (39142047127672742194, 2 ** 48 * 3 ** 12)  # Pandoro107's crossed clock-48 caller (D < S, family five)


@pytest.fixture(scope="module")
def src():
    return pairs.Source(S0, S1, 31)


def brute(src, kb):
    """independent control (brute95.py): every backward form, partner arm by exact forward iteration; no pair law"""
    out = set()
    stack = [(src.X0, src.X1, "")]
    while stack:
        A, B, w = stack.pop()
        k = len(w)
        if k:
            f = pairs.fwd(9 * A - 1, 9 * B, k)
            if f is not None and f[:2] == (src.Y0, src.Y1):
                out.add(("S", k, w))
            if (A + 1) % 9 == 0 and B % 9 == 0:
                f = pairs.fwd((A + 1) // 9, B // 9, k)
                if f is not None and f[:2] == (src.Y0, src.Y1):
                    out.add(("X", k, w))
        if k == kb:
            continue
        stack.append((2 * A, 2 * B, w + "0"))
        if B % 3 == 0 and (2 * A - 1) % 3 == 0:
            stack.append(((2 * A - 1) // 3, 2 * B // 3, w + "1"))
    return out


def test_source_heads(src):
    assert (src.TB, src.G, src.J0, src.OS) == (4, 44, 35, 12)
    assert src.Y0 == 81 * src.X0 - 44 and src.Y1 == 81 * src.X1
    with pytest.raises(ValueError):
        pairs.Source(S0, S1, 40)                              # 2^40 does not divide the slope


def test_matches_brute_force_to_clock_18(src):
    want = brute(src, 18)
    assert len(want) > 10
    for eng in ("c", "py"):
        rows, sm = pairs.census(src, 500.0, 18, engine=eng)    # no price cut
        assert sm["complete"]
        assert {(r["kind"], r["clock"], r["word"]) for r in rows} == want
        assert len(rows) == len(want)


def test_c_and_python_twin_agree_with_budget(src):
    for kmax, budget in ((16, 0), (22, 5000), (30, 40000)):
        a = pairs.census(src, 500.0, kmax, budget, engine="c")
        b = pairs.census(src, 500.0, kmax, budget, engine="py")
        assert a[0] == b[0]
        for kd in "SX":
            pa, pb = a[1]["by_orientation"][kd], b[1]["by_orientation"][kd]
            assert pa == pb


def test_budget_cutoff_reports_partial(src):
    rows, sm = pairs.census(src, 500.0, 40, budget=3000)
    assert not sm["complete"] and "PARTIAL" in sm["coverage"]
    s, x = sm["by_orientation"]["S"], sm["by_orientation"]["X"]
    assert s["budget_hit"] and s["nodes"] == 3000 and s["frontier"] > 0
    assert x.get("not_started") and x["nodes"] == 0          # budget is shared: crossed never started
    assert {t["status"] for t in s["top"]} <= {"finished", "partial", "untouched"} and "partial" in {t["status"] for t in s["top"]}
    # partial list is a subset of the complete one; a bigger budget never loses callers
    full, fs = pairs.census(src, 500.0, 20)
    assert fs["complete"] and fs["by_orientation"]["S"]["frontier"] == 0
    key = lambda rs: {(r["kind"], r["clock"], r["word"]) for r in rs}
    r2, _ = pairs.census(src, 500.0, 20, budget=200000)
    assert key(rows) <= key(r2) <= key(full)


def test_price_and_residue_filters(src):
    rows, sm = pairs.census(src, 0.0, 28, residue=pairs.parse_residue("18/32"), kinds=("S",))
    assert rows and all(r["r1"] <= 1e-9 and r["clock"] >= 5 for r in rows)
    assert all(r["D0"] % 32 == 18 for r in rows)
    allrows, _ = pairs.census(src, 0.0, 28, kinds=("S",))
    assert len(allrows) > len(rows)
    assert {r["word"] for r in rows} == {r["word"] for r in allrows if r["D0"] % 32 == 18 and r["clock"] >= 5}
    assert pairs.parse_residue("82/288") == (5, 18, 2, 1)
    with pytest.raises(ValueError):
        pairs.parse_residue("1/10")


def test_pandoro_complete_D_le_S_line_straight(src):
    """Pandoro107's D<S census (residue D = 82 mod 288, odd <= J0-2): S itself at clock 31 and nothing else up to clock 31"""
    rows, sm = pairs.census(src, 0.0, 31, residue=pairs.parse_residue("82/288"), omax_drop=2, kinds=("S",))
    assert sm["complete"]
    assert [(r["kind"], r["clock"], r["D0"], r["D1"]) for r in rows] == [("S", 31, S0, S1)]
    assert rows[0]["r0"] == 0.0


def test_pandoro_crossed_clock_48_caller_replays(src):
    """the crossed clock-48 caller (too deep to rediscover in a test: 6e9 nodes) is an exact crossed contact at D/S = 2^-0.43"""
    D0, D1 = PAN_CROSSED
    rng = random.Random(1)
    ident, ints = pairs.check_caller(src, "X", 48, D0, D1, rng)
    assert ident and ints == 20
    for d0, d1 in ((D0 + 2 ** 20, D1), (D0 + 2 ** 48, D1), (D0, 3 * D1)):
        i2, n2 = pairs.check_caller(src, "X", 48, d0, d1, rng)
        assert not i2 and n2 == 0
    assert abs(pairs.log2(D0 / S0) + 0.43) < 0.01


def test_replay_and_perturbation_controls(src, tmp_path):
    rows, sm = pairs.census(src, 500.0, 18)
    rep = pairs.replay(src, rows, perturb=True)
    assert rep["callers"] == len(rows) and rep["failures"] == 0
    assert all(all(r["perturb_broken"]) and len(r["perturb_broken"]) == 3 for r in rep["report"])
    # TSV round trip, then a tampered row is caught
    f = tmp_path / "c.tsv"
    pairs.write_tsv(str(f), src, rows, sm)
    src2, rows2 = pairs.read_tsv(str(f))
    assert src2.X0 == src.X0 and len(rows2) == len(rows)
    assert pairs.replay(src2, rows2, perturb=True)["failures"] == 0
    bad = list(rows2)
    bad[3] = dict(bad[3], D0=bad[3]["D0"] + 2 ** 20)
    assert pairs.replay(src2, bad)["failures"] == 1
    bad[3] = dict(rows2[3], clock=rows2[3]["clock"] + 1)
    assert pairs.replay(src2, bad)["failures"] >= 1


def test_cli_search_and_replay(tmp_path, capsys):
    out = tmp_path / "o.tsv"
    summ = tmp_path / "s.json"
    rc = cli.main(["pairs", "--S0", str(S0), "--S1", "2^31*3^23", "--clock", "31", "--max-clock", "16", "--e", "100",
                   "--out", str(out), "--summary", str(summ)])
    assert rc == 0
    sm = json.loads(summ.read_text())
    assert sm["complete"] and sm["callers"] == 14
    assert cli.main(["pairs", "--replay", str(out), "--perturb"]) == 0
    assert "replay: 14 callers, 0 failures" in capsys.readouterr().out
    rc = cli.main(["pairs", "--S0", str(S0), "--S1", "2^31*3^23", "--clock", "31", "--max-clock", "40", "--e", "100",
                   "--budget", "2000", "--out", str(out)])
    assert rc == 3                                            # partial coverage is a distinct exit code


def test_sub_line(src):
    """k = 3w+2 sub-line of the base line: callers are the same word class, a different head"""
    base = pairs.Source(S0 // 3 * 0 + 52901429920393701682, 2 ** 31 * 3 ** 22, 31, sub=(0, 3))
    assert base.X1 == src.X1 and base.X0 == src.X0
    sub2 = pairs.Source(S0, 2 ** 31 * 3 ** 22, 31, sub=(2, 3))
    rows, sm = pairs.census(sub2, 500.0, 16)
    assert sm["complete"] and pairs.replay(sub2, rows)["failures"] == 0
