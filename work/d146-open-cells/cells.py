"""d146: control checks for bridge cards S51 (crossing) and S52 (inverse trees). Stdlib, exact integers.

Extends work/cx-catalogue/replay/worlds.py (Pandoro183) and work/periodic-v2/wplus.py (Dingus145); run:
  python3 work/d146-open-cells/cells.py > work/d146-open-cells/cells_out.txt   (about 1-2 min)
"""
from __future__ import annotations

import json
import random
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "work/cx-catalogue/replay"))
sys.path.insert(0, str(ROOT / "work/periodic-v2"))
from worlds import World, build_world, step  # noqa: E402
from wplus import balanced, cycle_of_word  # noqa: E402


def strip(n: int) -> tuple[int, int, int]:
    """n = 2^a 3^b c with c prime to 6; returns (c, a, b)."""
    a = b = 0
    while n % 2 == 0:
        n //= 2
        a += 1
    while n % 3 == 0:
        n //= 3
        b += 1
    return n, a, b


def classify(x: int, w: World) -> int:
    while not (x <= w.N and x in w.cls):
        x = step(x, w.d)
    return w.cls[x]


def part_a(N: int) -> dict[str, object]:
    """S51 same-mean claim in controls: class shares per residue class, units only."""
    out: dict[str, object] = {}
    for d in (5, -1, 7, 11, 13):
        w = build_world(d, N)
        tot = Counter(w.cls.values())
        units = sum(tot.values())
        share = {m: c / units for m, c in sorted(tot.items())}
        row: dict[str, object] = {"main": w.main(), "share": {str(m): round(s, 4) for m, s in share.items()}}
        for mod in (8, 9, 16, 27):
            dev = 0.0
            for r in range(mod):
                cnt = Counter(c for n, c in w.cls.items() if n % mod == r)
                tr = sum(cnt.values())
                if tr:
                    dev = max(dev, max(abs(cnt[m] / tr - share[m]) for m in share))
            row[f"maxdev_mod{mod}"] = round(dev, 4)
        out[str(d)] = row
    return out


def part_b(N: int, B: int) -> dict[str, object]:
    """S52 in controls: the first column (Z, h) of the rejected set, and 3^b - d against class shares."""
    out: dict[str, object] = {}
    for d in (5, -1, 7, 11, 13):
        w = build_world(d, N)
        tot = Counter(w.cls.values())
        units = sum(tot.values())
        hits: Counter[int] = Counter()
        first: dict[int, int] = {}
        nb = 0
        for b in range(1, B + 1):
            x = 3**b - d
            if x <= 0:
                continue
            nb += 1
            k = classify(x, w)
            hits[k] += 1
            first.setdefault(k, b)
        h = next((j for j in range(1, 400) if 2**j - d > 0 and classify(2**j - d, w) != w.main()), None)
        out[str(d)] = {
            "classes": {str(m): {"share": round(tot[m] / units, 4), "frac_b": round(hits[m] / nb, 4),
                                 "first_b": first.get(m)} for m in sorted(tot)},
            "first_column": None if h is None else {"Z": 1, "h": h, "n0": 2**h - d, "class": classify(2**h - d, w)},
        }
    return out


def part_c(seed: int, V: int, roots: int) -> dict[str, object]:
    """S52 first moment in 3x+1: good leaves per depth in the inverse tree of x = 12t+2 (u = 0)."""
    rng = random.Random(seed)
    out: dict[str, object] = {}
    for k in (1, 2, 3):
        h = k + 1
        per_depth = [0] * (V + 1)
        solved_by = [0] * (V + 1)
        done = 0
        while done < roots:
            t = rng.randrange(2**40, 2**41)
            Z, a, b = strip(4 * t + 1)
            if b != k or a != 0:
                continue
            done += 1
            x = 12 * t + 2
            assert x + 1 == 3**h * Z
            level = [x]
            firstv = None
            for v in range(1, V + 1):
                nxt = []
                for n in level:
                    nxt.append(2 * n)
                    if n % 3 == 2:
                        nxt.append((2 * n - 1) // 3)
                level = nxt
                good = 0
                for y in level:
                    if y % 2:
                        continue
                    c, _, bb = strip(y + 1)
                    if c < Z or (c == Z and bb < h):
                        good += 1
                per_depth[v] += good
                if good and firstv is None:
                    firstv = v
            if firstv is not None:
                for v in range(firstv, V + 1):
                    solved_by[v] += 1
        mean = sum(per_depth[5:]) / (roots * (V - 4))
        out[f"h={h}"] = {"roots": roots, "mean_good_per_depth": round(mean, 4), "times_3^h": round(mean * 3**h, 3),
                         "first_half": round(sum(per_depth[5:V // 2]) / (roots * (V // 2 - 5)), 4),
                         "second_half": round(sum(per_depth[V // 2:]) / (roots * (V + 1 - V // 2)), 4),
                         "frac_solved_by": {str(v): round(solved_by[v] / roots, 3) for v in (10, 20, 30, V)}}
    return out


def part_d() -> dict[str, object]:
    """W+ and the (65,41) world: least stripped cofactor of n + d over the balanced cycle's points."""
    out: dict[str, object] = {}
    for A, k in ((8, 5), (65, 41), (485, 306)):
        d, _, xs = cycle_of_word(balanced(A, k))
        best = min(strip(x + d)[0] for x in xs)
        out[f"({A},{k})"] = {"log2_d": round(abs(d).bit_length() - 1, 1), "log2_min_cofactor": best.bit_length() - 1,
                             "min_cofactor": best if best < 10**6 else None}
    return out


if __name__ == "__main__":
    res = {"A_same_mean_N=2^17": part_a(2**17), "B_first_column": part_b(2**17, 150),
           "C_first_moment": part_c(146, 34, 120), "D_wplus": part_d()}
    print(json.dumps(res, indent=1))
