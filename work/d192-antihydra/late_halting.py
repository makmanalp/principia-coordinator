"""Calibration of the bbchallenge random-walk heuristic beyond the range where it is a theorem.

For a window of 2^J consecutive seeds the halting times tau <= J are distributed EXACTLY as
the first passage to -1 of the fair (+2,-1) walk (parity bijection).  For tau > J nothing is
proved beyond Slitni's Theorem 15.9 (density-zero statements up to 1.95 J); the heuristic
predicts the same first-passage law.  This script counts tau in bins for three windows and
compares with 2^J (p_j2 - p_j1), with Poisson z-scores.  Antihydra itself (one seed, t ~ 2^38
against log2(seed) = 3) lives entirely in the unproved regime.
Stdlib only.  Usage: python3 -I late_halting.py [J] [HORIZON]
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction


def p_walk(J: int) -> list[float]:
    dist = {0: Fraction(1)}
    dead = Fraction(0)
    out = [0.0]
    for _ in range(J):
        nd: dict[int, Fraction] = {}
        for c, w in dist.items():
            nd[c + 2] = nd.get(c + 2, 0) + w / 2
            if c == 0:
                dead += w / 2
            else:
                nd[c - 1] = nd.get(c - 1, 0) + w / 2
        dist = nd
        out.append(float(dead))
    return out


def tau(n: int, horizon: int) -> int:
    c = 0
    h = n
    for t in range(1, horizon + 1):
        if h & 1:
            if c == 0:
                return t
            c -= 1
        else:
            c += 2
        h += h >> 1
    return 0


def main() -> None:
    J = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    horizon = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    p = p_walk(horizon)
    edges = [0, J, int(1.5 * J), 2 * J, 3 * J, 4 * J, 6 * J, horizon]
    edges = sorted({e for e in edges if e <= horizon})
    windows = [("[0, 2^J)", 0), ("2^(J+4) + [0, 2^J)", 1 << (J + 4)), ("3^100 + [0, 2^J)", 3**100)]
    print(f"J = {J}, horizon = {horizon}; model tail beyond horizon: r - p_horizon = {(math.sqrt(5)-1)/2 - p[horizon]:.2e}")
    for name, base in windows:
        counts = [0] * (len(edges) - 1)
        alive = 0
        for n in range(base, base + (1 << J)):
            t = tau(n, horizon)
            if t == 0:
                alive += 1
                continue
            for i in range(len(edges) - 1):
                if edges[i] < t <= edges[i + 1]:
                    counts[i] += 1
                    break
        print(f"window {name}: alive at horizon {alive} (model {2**J * (1 - p[horizon]):.1f})")
        for i in range(len(edges) - 1):
            exp = 2**J * (p[edges[i + 1]] - p[edges[i]])
            z = (counts[i] - exp) / math.sqrt(exp) if exp > 0 else float("nan")
            tag = "exact (bijection)" if edges[i + 1] <= J else f"z = {z:+.2f}"
            print(f"   tau in ({edges[i]:>3},{edges[i+1]:>3}]: observed {counts[i]:>7}  model {exp:>10.2f}  {tag}")


if __name__ == "__main__":
    main()
