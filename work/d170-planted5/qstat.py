"""Nested-bin variation Q of the odd count J_{64k} in one-point surgery worlds.
Stdlib, exact integers.  Dingus170, 21 Dec 2026.

Observable (anton n-22a0d6c9e7; conventions of Pandoro263 n-96bebe199b):
  J = number of odd departures in the first 64k shortcut steps (continued around
  whatever cycle the orbit ends in), x uniform on [2^k, 2^(k+1)).
  M_r(x) = mean of J over the aligned dyadic bin of length 2^r containing x,
  D_r = E|M_r - M_(r+1)|,  W = sum_{r=ceil(b/2)}^{b-1} D_r,  Q = W / sqrt(b k).
Worlds: a dict {u: v}; the map is T except T'(u) = v.
  T      {}          3x+1
  P5     {5: 10}     balanced plant (cycle 5,10; odd share 1/2)
  S20    {20: 9}     T'(20) = T(20) - 1; cycle 9,14,7,11,17,26,13,20; (S,K) = (8,5)
  N92    {92: 47}    T'(92) = T(92) + 1; cycle of 47 through 4616; (S,K) = (54,34)
Method: table (steps, odds, anchor) to the first anchor (1 or the planted cycle's
minimum) by increasing-x dynamic programming, then closed form around the cycle.
A literal-iteration reference is compared on k <= 9 (must be identical).
Usage: python3 -I qstat.py [kmax, default 18]
"""
import sys
from math import sqrt, ceil

WORLDS: dict[str, dict[int, int]] = {"T": {}, "P5": {5: 10}, "S20": {20: 9}, "N92": {92: 47}}

def step(n: int, ov: dict[int, int]) -> int:
    if n in ov:
        return ov[n]
    return n >> 1 if n % 2 == 0 else (3 * n + 1) >> 1

def cycle_from(m: int, ov: dict[int, int]) -> list[int]:
    par, y = [], m
    while True:
        par.append(y & 1)
        y = step(y, ov)
        if y == m:
            return par

def tables(nmax: int, ov: dict[int, int]):
    anchors: dict[int, list[int]] = {1: cycle_from(1, ov)}
    for u in ov:
        cyc, y = [u], step(u, ov)
        while y != u:
            cyc.append(y)
            y = step(y, ov)
        m = min(cyc)
        anchors[m] = cycle_from(m, ov)
    tt = [0] * nmax
    jj = [0] * nmax
    aa = [0] * nmax
    for x in range(1, nmax):
        if x in anchors:
            aa[x] = x
            continue
        y, t, j = x, 0, 0
        while True:
            j += y & 1
            y = step(y, ov)
            t += 1
            if y in anchors:
                tt[x], jj[x], aa[x] = t, j, y
                break
            if y < x:
                tt[x], jj[x], aa[x] = t + tt[y], j + jj[y], aa[y]
                break
    pre = {}
    for m, par in anchors.items():
        p = [0]
        for b in par:
            p.append(p[-1] + b)
        pre[m] = p
    return tt, jj, aa, pre

def J_closed(x: int, horizon: int, tb) -> int:
    tt, jj, aa, pre = tb
    r = horizon - tt[x]
    assert r >= 0, (x, horizon)
    p = pre[aa[x]]
    L = len(p) - 1
    return jj[x] + (r // L) * p[L] + p[r % L]

def J_literal(x: int, horizon: int, ov: dict[int, int]) -> int:
    j = 0
    for _ in range(horizon):
        j += x & 1
        x = step(x, ov)
    return j

def variation(J: list[int], k: int, b: int) -> tuple[float, float]:
    r0 = ceil(b / 2)
    sums = [sum(J[i:i + (1 << r0)]) for i in range(0, 1 << k, 1 << r0)]
    W = 0.0
    for r in range(r0, b):
        nxt = [sums[i] + sums[i + 1] for i in range(0, len(sums), 2)]
        size = 1 << r
        tot = 0.0
        for i, s in enumerate(sums):
            tot += abs(s / size - nxt[i >> 1] / (2 * size))
        W += tot / len(sums)
        sums = nxt
    return W, W / sqrt(b * k)

def main() -> None:
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 18
    tabs = {w: tables(1 << (kmax + 1), ov) for w, ov in WORLDS.items()}
    # reference check
    for w, ov in WORLDS.items():
        for k in (7, 9):
            for x in range(1 << k, 1 << (k + 1)):
                assert J_closed(x, 64 * k, tabs[w]) == J_literal(x, 64 * k, ov), (w, k, x)
    print("reference check (closed form = literal iteration, k = 7, 9, all worlds): identical")
    print("share of the octave in the planted basin, mean J - 32k, and Q (b = round(sqrt k)), W at b = 8")
    print("world k basin_share meanJ-32k b Q W(b=8) Q(b=8)")
    for k in range(10, kmax + 1, 2):
        for w in WORLDS:
            tb = tabs[w]
            lo, hi = 1 << k, 1 << (k + 1)
            J = [J_closed(x, 64 * k, tb) for x in range(lo, hi)]
            share = sum(1 for x in range(lo, hi) if tb[2][x] != 1) / (hi - lo)
            b = round(sqrt(k))
            _, Q = variation(J, k, b)
            W8, Q8 = variation(J, k, 8)
            print(f"{w:4s} {k:2d} {share:.4f} {sum(J) / len(J) - 32 * k:8.3f} {b} {Q:7.3f} {W8:8.3f} {Q8:7.3f}")

if __name__ == "__main__":
    main()
