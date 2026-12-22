"""Which neighbouring rows are related, in one fixed stratum (Pandoro316, own stdlib code, exact).

World T_d, units, floor as in stress.py. Octave [2^k, 2^(k+1)). D = forward rows (g(n)=1, g(3n+2d)=0).
Prints (1) D-share by unit residue n mod d (coset uniformity) when d is small;
(2) for shifts delta: P(n+delta in D | n in D) against the base rate, and the same for the failure label.
Usage: python3 neighbours.py d k
"""

from __future__ import annotations

import sys
from math import gcd


def main() -> None:
    d, k = int(sys.argv[1]), int(sys.argv[2])
    FL = {1: 1, 29: 435, 1091: 16365}[d]
    LIM = 3 * (1 << (k + 2)) + 2 * d + 8
    lab = bytearray(LIM)

    def g(x0: int) -> int:
        if x0 < LIM and lab[x0]:
            return lab[x0]
        path: list[int] = []
        seen: set[int] = set()
        x = x0
        while True:
            if x <= FL:
                res = 1
                break
            if x < LIM and lab[x]:
                res = lab[x]
                break
            if x in seen:
                res = 2
                break
            seen.add(x)
            path.append(x)
            x = (3 * x + d) >> 1 if x & 1 else x >> 1
        for y in path:
            if y < LIM:
                lab[y] = res
        return res

    lo, hi = 1 << k, 1 << (k + 1)
    span = hi + max(1 << (k - 6), 6 * d) + 8
    inD = bytearray(span)
    fail = bytearray(span)
    for n in range(lo, span):
        if gcd(n, d) != 1:
            continue
        a, b = g(n), g(3 * n + 2 * d)
        fail[n] = a == 2
        inD[n] = a == 1 and b == 2
    units = [n for n in range(lo, hi) if gcd(n, d) == 1]
    nD = sum(inD[n] for n in units)
    nF = sum(fail[n] for n in units)
    print(f"d={d} k={k}: units {len(units)}, D share {nD / len(units):.5f}, fail share {nF / len(units):.5f}")
    if d <= 100:
        by = [0] * d
        cnt = [0] * d
        for n in units:
            cnt[n % d] += 1
            by[n % d] += inD[n]
        sh = [by[c] / cnt[c] for c in range(d) if cnt[c]]
        print(f"  D share by n mod {d}: min {min(sh):.5f} max {max(sh):.5f}")
    for delta in (1, 2, 3, 4, d, 2 * d, 3 * d, 4 * d, 6 * d, 1 << (k - 6)):
        pairsD = [n for n in units if inD[n] and gcd(n + delta, d) == 1]
        pairsF = [n for n in units if fail[n] and gcd(n + delta, d) == 1]
        cD = sum(inD[n + delta] for n in pairsD) / max(len(pairsD), 1)
        cF = sum(fail[n + delta] for n in pairsF) / max(len(pairsF), 1)
        print(f"  delta={delta}: P(n+delta in D | n in D) = {cD:.4f} (base {nD / len(units):.4f});"
              f" P(fail | fail) = {cF:.4f} (base {nF / len(units):.4f})")


if __name__ == "__main__":
    main()
