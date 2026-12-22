#!/usr/bin/env python3
"""Joint label tables on the candidate set C_k (brief n-a9bd8a5d1a, section 1), stdlib reference.

Pandoro305, part m-9f481d1d5e37. Map T_c(2x) = x, T_c(2x+1) = (3(2x+1)+c)/2, c in {1, -1, 5}.
Arm A = n, arm B = T_c(2n+1) = 3n + (3+c)/2 (both arms coupled through n). H = 2^U.
C_k = rows with (1) both first dates below H within the window, (2) u != v, (3) persistent sign of
d_i = 1 + J_i(B) - J_i(A) on ceil(k/2) <= i < sigma and |d_sigma| > k^(1/3) with that sign.
U is a parameter: U = floor(k^(1/4)) is the literal brief (degenerate at k <= 80: H = 4); the scaled runs use a
fixed U so that every cycle minimum is below H.

Labels: for c = -1, 5 the cycle an orbit ends in (named by its least element); for c = 1 every landing reaches 1,
so the label is 'slow' = t(y) > M, t(y) = steps from y to [1, 15].
Output: one JSON line per (c, k, U) with exact integer counts.
Usage: tables.py --c -1 --k 24 --U 10 [--sample 2^18 --seed S | --full] [--M 29] [--broken]
"""

from __future__ import annotations

import argparse
import json
import math
import random
import sys

CAP = 200_000  # step cap when searching for a cycle (raises if exceeded)
MEMO_MAX = 1 << 22  # memoize labels of small values only


def step(x: int, c: int) -> int:
    return (3 * x + c) >> 1 if x & 1 else x >> 1


def cycle_label(y: int, c: int, memo: dict[int, int]) -> int:
    """Least element of the cycle that the T_c-orbit of y > 0 ends in."""
    path = []
    seen: dict[int, int] = {}
    x = y
    while x not in memo and x not in seen:
        seen[x] = len(path)
        path.append(x)
        x = step(x, c)
        if len(path) > CAP:
            raise RuntimeError(f"no cycle from {y}")
    if x in memo:
        lab = memo[x]
    else:  # found a new cycle starting at index seen[x]
        lab = min(path[seen[x]:])
    for z in path:
        if z < MEMO_MAX:
            memo[z] = lab
    return lab


def time_to_small(y: int, c: int, memo: dict[int, int]) -> int:
    """Steps from y to the first value in [1, 15] (c = 1 only)."""
    if y in memo:
        return memo[y]
    t, x = 0, y
    while x > 15:
        x = step(x, c)
        t += 1
    if y < MEMO_MAX:
        memo[y] = t
    return t


def run(c: int, k: int, U: int, rows, M: int, broken: bool) -> dict:
    H = 1 << U
    k2 = -(-k // 2)
    gap = k ** (1.0 / 3.0)
    centre = math.floor((k - U) / (1 - 0.5 * math.log2(3)))
    rad = math.isqrt(k)
    if rad * rad < k:
        rad += 1
    rad *= math.ceil(math.log2(k))
    lo, hi = centre - rad, centre + rad
    off = (3 + c) // 2
    memo_lab: dict[int, int] = {}
    memo_t: dict[int, int] = {}

    def lab(y: int) -> object:
        if c == 1:
            return int(time_to_small(y, c, memo_t) > M)
        return cycle_label(y, c, memo_lab)

    tot = 0
    landed_both = 0
    eq_uv = 0
    nC = 0
    sgn = {1: 0, -1: 0}
    joint_C: dict[str, int] = {}
    joint_all: dict[str, int] = {}  # unconditioned (label n, label B0) over every row
    margv_all: dict[str, int] = {}
    margu_all: dict[str, int] = {}
    capped = 0  # kept for the output format; always 0 now
    for n in rows:
        tot += 1
        a, b = n, 3 * n + off
        ja = jb = 0
        ta = tb = -1
        u = v = 0
        pos_ok = neg_ok = True
        cond3 = False
        sigma_done = False
        i = 0
        while i <= hi:
            if ta < 0 and a < H:
                ta, u = i, a
            if tb < 0 and b < H:
                tb, v = i, b
            d = 1 + jb - ja
            if not sigma_done:
                if ta >= 0 or tb >= 0:
                    sigma_done = True
                    cond3 = (pos_ok and d > gap) or (neg_ok and -d > gap)
                    s = 1 if (pos_ok and d > gap) else -1
                elif i >= k2:
                    if d <= 0:
                        pos_ok = False
                    if d >= 0:
                        neg_ok = False
            if ta >= 0 and tb >= 0:
                break
            if ta < 0:
                if a & 1:
                    ja += 1
                a = step(a, c)
            if tb < 0:
                if b & 1:
                    jb += 1
                b = step(b, c)
            i += 1
        # unconditioned labels: the label is T-invariant, so label the arm's current value directly
        # (c = 1: the 'slow' label belongs to the first value below H, so descend to it first)
        ua, vb = a if ta < 0 else u, b if tb < 0 else v
        if c == 1:
            while ua >= H:
                ua = step(ua, c)
            while vb >= H:
                vb = step(vb, c)
        lu, lv = lab(ua), lab(vb)
        key = f"{lu}|{lv}"
        joint_all[key] = joint_all.get(key, 0) + 1
        margu_all[str(lu)] = margu_all.get(str(lu), 0) + 1
        margv_all[str(lv)] = margv_all.get(str(lv), 0) + 1
        if ta < 0 or tb < 0:
            continue
        landed_both += 1
        if u == v:
            eq_uv += 1
        inwin = lo <= ta <= hi and lo <= tb <= hi
        if not (inwin and u != v and cond3):
            continue
        if broken and v % 5 == 0:  # deliberately broken selection: peeks at the label (control)
            continue
        nC += 1
        sgn[s] += 1
        joint_C[key] = joint_C.get(key, 0) + 1
    return {
        "c": c, "k": k, "U": U, "H": H, "M": M if c == 1 else None, "window": [lo, hi],
        "rows": tot, "landed_both_in_cap": landed_both, "u_eq_v": eq_uv, "C": nC,
        "sign": sgn, "joint_C": joint_C, "joint_all": joint_all,
        "marg_u_all": margu_all, "marg_v_all": margv_all, "capped": capped, "broken": broken,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--c", type=int, required=True)
    ap.add_argument("--k", type=int, required=True)
    ap.add_argument("--U", type=int, default=-1, help="-1 = literal floor(k^(1/4))")
    ap.add_argument("--sample", type=int, default=1 << 18)
    ap.add_argument("--seed", type=int, default=-1)
    ap.add_argument("--full", action="store_true")
    ap.add_argument("--M", type=int, default=-1)
    ap.add_argument("--broken", action="store_true")
    a = ap.parse_args()
    U = a.U
    if U < 0:  # literal floor(k^(1/4)), exact
        U = 0
        while (U + 1) ** 4 <= a.k:
            U += 1
    M = a.M if a.M >= 0 else round((U - 4) / (1 - 0.5 * math.log2(3)))
    if a.full:
        rows = range(1 << a.k, 1 << (a.k + 1))
        seed = None
    else:
        seed = a.seed if a.seed >= 0 else 1000 * a.k + (a.c % 1000)
        rng = random.Random(seed)
        rows = ((1 << a.k) + rng.getrandbits(a.k) for _ in range(a.sample))
    out = run(a.c, a.k, U, rows, M, a.broken)
    out["mode"] = "full" if a.full else f"sample {a.sample} seed {seed}"
    print(json.dumps(out), flush=True)
    sys.stdout.flush()


if __name__ == "__main__":
    main()
