"""Depth-0 probe: per-offset rows and a longer merger horizon m = h k (numpy).

Same window, multiplicities and oracle as ld.py, depth t = 0 only (x_0 = x - a,
a = j mod 32). The balanced-merger test and the delayed label both use date m = h k
instead of k: failed = (T^m x, odd count) differ; bad = the walk from T^m x exits above
L. For h = 1 the rows summed over a equal the t = 0 row of ld.py (checked by `check`).
h > 1 is NOT anton's construction at scale k; it is a probe of what failed pairs look
like when failure is rarer.

Run: uv run --with numpy python ld_probe.py run --k 18 --h 1 --h 2 --h 3 > probe.jsonl
"""

from __future__ import annotations

import argparse
import json

import numpy as np

from ld import WORLDS, codes, count_below, run_case


def probe(k: int, world: str, cap_name: str, h: int) -> list[dict[str, object]]:
    q, add, plant = WORLDS[world]
    big, n = 1 << k, 1 << (k - 5)
    cap = {"3X": 3 * big, "kX": k * big, "64X": 64 * big}[cap_name]
    xs = np.arange(big, 2 * big + n - 1, dtype=np.int64)
    state = xs.copy()
    odd_count = np.zeros(xs.size, dtype=np.int64)
    for _ in range(h * k):
        odd = state & 1
        state = np.where(odd == 1, (q * state + add) >> 1, state >> 1)
        odd_count += odd
    assert int(state.max()) < 1 << 54 and h * k < 256
    key = (state << 8) | odd_count
    code, _ = codes(state, cap, q, add, plant)
    # not1: the walk does not end at 1 below the cap. In world 3x+1p5 this is the stay
    # bit of late.md's control, where first arrival at 5 counts as an exit.
    bits = {
        "stay": (code == 0).astype(np.int64),
        "cyc": (code == 2).astype(np.int64),
        "not1": (code != 1).astype(np.int64),
    }
    lo = np.maximum(0, xs - 2 * big + 1)
    hi1 = np.minimum(n - 1, xs - big) + 1
    idx = np.arange(xs.size)
    rows: list[dict[str, object]] = []
    for a in range(32):
        wgt = count_below(hi1, 0, 32, a) - count_below(lo, 0, 32, a)
        sel = wgt > 0
        i1 = idx[sel]
        i2 = i1 - a
        wg = wgt[sel]
        diff = key[i1] != key[i2]
        row: dict[str, object] = {
            "world": world,
            "k": k,
            "cap": cap_name,
            "h": h,
            "a": a,
            "XN": big * n,
        }
        row["pairs"] = int(wg.sum())
        row["fail"] = int(wg[diff].sum())
        row["same_value_unbalanced"] = int(wg[diff & (state[i1] == state[i2])].sum())
        wf = wg * diff
        for b, arr in bits.items():
            u1, u2 = arr[i1], arr[i2]
            f1, f2, f12 = (
                int((wf * u1).sum()),
                int((wf * u2).sum()),
                int((wf * u1 * u2).sum()),
            )
            row[f"{b}_all1"] = int((wg * u1).sum())
            row[f"{b}_f1"], row[f"{b}_f2"], row[f"{b}_f12"] = f1, f2, f12
            row[f"{b}_dis"] = f1 + f2 - 2 * f12
        rows.append(row)
    return rows


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run", "check"])
    ap.add_argument("--k", type=int, action="append")
    ap.add_argument("--h", type=int, action="append")
    ap.add_argument("--world", action="append", choices=sorted(WORLDS))
    ap.add_argument("--cap", action="append", choices=["3X", "kX", "64X"])
    args = ap.parse_args()
    if args.cmd == "check":
        for world in ("3x+1", "3x-1", "3x+1p5"):
            ref = run_case(14, world, ["3X"])[0]
            rows = probe(14, world, "3X", 1)
            for name in (
                "pairs",
                "fail",
                "stay_dis",
                "stay_f1",
                "cyc_dis",
                "cyc_f2",
                "same_value_unbalanced",
            ):
                assert sum(int(str(r[name])) for r in rows) == ref[name], (world, name)
        print(
            "check ok: h = 1 rows sum to the t = 0 row of ld.py (k = 14, three worlds)"
        )
        return
    for world in args.world or ["3x+1"]:
        for cap in args.cap or ["3X"]:
            for k in args.k or [16]:
                for h in args.h or [1]:
                    for row in probe(k, world, cap, h):
                        print(json.dumps(row), flush=True)


if __name__ == "__main__":
    main()
