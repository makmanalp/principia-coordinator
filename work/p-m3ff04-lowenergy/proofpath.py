"""Replay of the proof's own witness (the note's Steps 1-3), not the best witness.

For a word (a, c, K) and the largest B the theorem allows, B = (K - 14)/8.64,
follow the proof: Step 1 (first run) if j_0 is large, else the pigeonhole of Step 3:
among the l+2 positions j_0..j_0+l+1, l = floor((K-3-j_0)/2), two carry the same
l-block (Sturmian complexity <= l+1).  Check that the witness violates
    M + 1 < max(kappa j - d_j, kappa j' - d_j') + B,
so an integer cycle with log2(x_0 + K/3) <= B is impossible.  Also checks the
complexity bound itself.     python3 -I proofpath.py
"""
from __future__ import annotations

import math
import os
import random
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -I drops the script dir
from beatty import KAPPA, KAPPA_FR, deltas  # noqa: E402


def margin(d: list[int], j: int, jp: int, ell: int) -> float:
    K = len(d)
    g = [d[i + 1] - d[i] for i in range(K - 1)]
    assert 0 <= j < jp and jp + ell <= K - 1
    assert all(g[j + i] == g[jp + i] for i in range(ell)), "not a repeat"
    M = ell + d[j + ell] - d[j]
    return M + 1 - max(KAPPA * j - d[j], KAPPA * jp - d[jp])


def proof_witness(a: Fraction, c: Fraction, K: int, B: float) -> tuple[str, float]:
    d = deltas(a, c, K)
    j0 = math.ceil(c / a)
    r = min(j0, K - 1)
    if r >= KAPPA + B:
        return "step1", margin(d, 0, 1, r - 1)
    assert K > j0 + 4
    ell = (K - 3 - j0) // 2
    g = [d[i + 1] - d[i] for i in range(K - 1)]
    seen: dict[tuple[int, ...], int] = {}
    for j in range(j0, j0 + ell + 2):
        blk = tuple(g[j : j + ell])
        if blk in seen:
            return "pigeonhole", margin(d, seen[blk], j, ell)
        seen[blk] = j
    raise AssertionError(("complexity bound failed", a, c, K, ell))


def main() -> None:
    rng = random.Random(7)
    counts: dict[str, int] = {}
    worst = 1e9
    n = 0
    for _ in range(6000):
        K = rng.choice([60, 200, 400, 700, 1200, 2500, 6000])
        mode = rng.random()
        den = rng.randrange(2, 40) if mode < 0.3 else rng.randrange(40, 3000) if mode < 0.6 else rng.randrange(10**5, 10**9)
        a = Fraction(rng.randrange(1, max(2, int(KAPPA * den))), den)
        if rng.random() < 0.2:
            a += Fraction(1, rng.randrange(10**3, 10**8))
        if not 0 < a < KAPPA_FR:
            continue
        B = (K - 14) / 8.64
        cmax = float(a) * (KAPPA + B) * 1.3
        c = Fraction(rng.randrange(0, int(cmax * 1000) + 1), 1000)
        kind, m = proof_witness(a, c, K, B)
        counts[kind] = counts.get(kind, 0) + 1
        worst = min(worst, m - B)
        assert m >= B, (a, c, K, kind, m, B)
        n += 1
    print(f"proofpath: {n} words; the proof's witness always has margin >= B = (K-14)/8.64; cases {counts}; least excess {worst:.2f}")


if __name__ == "__main__":
    main()
