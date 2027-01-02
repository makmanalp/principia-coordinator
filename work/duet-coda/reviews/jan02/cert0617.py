"""Independent replay of the certificate in n-07aeb5f5b8 (4/5 power; adapted from the n-9249a2dfda replay) (Alfred Rossi), written from the note's text.

Own evaluation of h and B with Python's decimal module (60 digits), rounded down at scale T
with a safety margin; exact Fractions for the grid and the products r_i^(7-k) r_j^k.
"""

from __future__ import annotations

import math
import sys
from decimal import Decimal, getcontext
from fractions import Fraction
from math import comb

getcontext().prec = 70
T = 10**28
MARGIN = 10**4  # units at scale T removed from every lower bound (1e-24, far below 1e-22)
LN2 = Decimal(2).ln()
LN3 = Decimal(3).ln()


def dec(x: Fraction) -> Decimal:
    return Decimal(x.numerator) / Decimal(x.denominator)


def h_of_t(t: Fraction) -> Decimal:
    """Entropy in bits of (1-t, t/2, t/2)."""
    if t == 0:
        return Decimal(0)
    td = dec(t)
    one = 1 - td
    val = -td * (td / 2).ln()
    if one > 0:
        val -= one * one.ln()
    return val / LN2


def B_of_r(r: Fraction) -> Decimal:
    y = 1 - r
    if y == 0:
        return Decimal(0)
    yd = dec(y)
    A = LN3 - Decimal(2) / 3
    return (2 * yd / (3 * LN2)) * (1 + LN3 - yd.ln() - yd / 3 - A * yd * yd / 3)


def floor_scaled(x: Decimal) -> int:
    return int((x * T).to_integral_value(rounding="ROUND_FLOOR")) - MARGIN


def iroot(n: int, k: int) -> int:
    """floor(n ** (1/k)) for n >= 0."""
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + k - 1) // k)
    while True:
        y = ((k - 1) * x + n // x ** (k - 1)) // k
        if y >= x:
            break
        x = y
    while x**k > n:
        x -= 1
    while (x + 1) ** k <= n:
        x += 1
    return x


def grid() -> list[Fraction]:
    pts = {Fraction(0)}
    for j in range(1, 57):
        a = Fraction(1, 2**j)
        b = min(Fraction(2, 2**j), Fraction(2, 3))
        n = 1
        while 8 * j * (1 - b) * n * n < 1500:
            n += 1
        for k in range(n + 1):
            pts.add(a + k * (b - a) / n)
    return sorted(pts)


def main() -> None:
    ts = grid()
    print("grid points", len(ts))
    rs = [1 - Fraction(3, 2) * t for t in ts]
    H = [max(0, floor_scaled(h_of_t(t))) if t else 0 for t in ts]
    G = [iroot(T * x**4, 5) for x in H]

    e = [T // 1000 * c for c in (0, 2, 4, 6, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55, 60, 65, 70, 75, 80, 90, 100,
                                 110, 120, 130, 135, 140)]
    e.append(-((-T) // 7))
    intervals = list(zip(e[:-1], e[1:]))
    print("intervals", len(intervals))

    def p(x: int) -> int:
        return iroot(T * x**4, 5)

    bcache: dict[tuple[int, int, int], int] = {}

    def Bs(i: int, j: int, k: int) -> int:
        key = (i, j, k)
        v = bcache.get(key)
        if v is None:
            v = max(0, floor_scaled(B_of_r(rs[i] ** (7 - k) * rs[j] ** k))) if (rs[i] != 1 or rs[j] != 1) else 0
            bcache[key] = v
        return v

    npoint = npair = 0
    per_int: dict[int, float] = {}
    pairs_seen: set[tuple[int, int]] = set()
    worst = (math.inf, None)
    fails = []
    N = len(ts)
    for idx, (lo, hi) in enumerate(intervals):
        if idx == 0:
            q = 0
        elif idx >= len(intervals) - 3:
            alpha = {len(intervals) - 3: 950, len(intervals) - 2: 925, len(intervals) - 1: 910}[idx]
            q = alpha * p(hi) // 1000
        else:
            q = p((lo + hi) // 2)
        # point masses
        for i in range(N):
            if lo <= H[i] <= hi:
                npoint += 1
                V = Bs(i, i, 0)  # r_i^7
                lhs = 1000 * T * V + (21 * 212 * (2 * q * G[i] - q * q) - 7 * 812 * H[i] * T)
                scale = 1000 * T * T
                ratio = lhs / scale / (7 * 0.812 * H[i] / T) if H[i] else math.inf
                if ratio < worst[0]:
                    worst = (ratio, ("point", idx, i))
                if lhs < 0:
                    fails.append(("point", idx, i))
        for m in (lo, hi):
            below = [i for i in range(N) if H[i] < m]
            above = [j for j in range(N) if H[j] > m]
            for i in below:
                for j in above:
                    npair += 1
                    pairs_seen.add((i, j))
                    a = H[j] - m
                    d = m - H[i]
                    D = a + d
                    V = 0
                    for k in range(8):
                        V += comb(7, k) * a ** (7 - k) * d**k * Bs(i, j, k)
                    J = (a * G[i] + d * G[j]) // D
                    lhs = 1000 * T * V + D**7 * (21 * 212 * (2 * q * J - q * q) - 7 * 812 * m * T)
                    ratio = lhs / (1000 * T * T * D**7) / (7 * 0.812 * m / T) if m else math.inf
                    per_int[idx] = min(per_int.get(idx, math.inf), ratio)
                    if ratio < worst[0]:
                        worst = (ratio, ("pair", idx, m, i, j))
                    if lhs < 0:
                        fails.append(("pair", idx, m, i, j))
    print("point checks", npoint, "pair checks", npair, "distinct pairs", len(pairs_seen))
    print("failures", len(fails), fails[:5])
    print("min relative slack (lhs / (7*.799*m) at scale 1, excluding m=0)", worst[0], worst[1])
    if worst[1] and worst[1][0] == "pair":
        _, idx, m, i, j = worst[1]
        print("  worst pair t_i, t_j =", float(ts[i]), float(ts[j]), "m/T =", m / T, "interval", idx)
    print("last three intervals: min relative slack", [(i, intervals[i][0] / T, intervals[i][1] / T, per_int.get(i)) for i in range(len(intervals) - 3, len(intervals))])
    sys.stdout.flush()


if __name__ == "__main__":
    main()
