"""Control family for any height-vs-length cycle argument: worlds 3x+d with a LONG primitive cycle and a SMALL d.

For each d coprime to 6, 1 <= d <= DMAX, walk T_d(n) = n/2 or (3n+d)/2 from every start 1 <= n <= NSTART with
gcd(n, d) = 1 (memoised) and record every cycle found: length k, odd steps m, minimum element.
A cycle point n of T_d is the rational 3x+1 cycle point n/d, of height log2 max(n, d).
Prints the record-setters for k as d grows, and the smallest height/log2(k) seen.
Usage: python3 -I long_cycles.py [DMAX] [NSTART]
"""
from __future__ import annotations

import sys
from math import gcd, log2


def cycles_of_world(d: int, nstart: int) -> list[tuple[int, int, int]]:
    state: dict[int, int] = {}  # 0 = on current path, 1 = done
    found: list[tuple[int, int, int]] = []
    for s in range(1, nstart + 1):
        if gcd(s, d) != 1:
            continue
        path: list[int] = []
        n = s
        while n not in state:
            state[n] = 0
            path.append(n)
            n = (3 * n + d) // 2 if n & 1 else n // 2
        if state[n] == 0:  # new cycle closed inside this path
            i = path.index(n)
            cyc = path[i:]
            found.append((len(cyc), sum(x & 1 for x in cyc), min(cyc)))
        for x in path:
            state[x] = 1
    return found


def main() -> None:
    dmax = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    nstart = int(sys.argv[2]) if len(sys.argv) > 2 else 1000
    best_k = 0
    best_ratio = 1e9
    print("# record-setters: d  k  m  n_min  2^k-3^m=d*?  height=log2 max(n_min,d)  height/log2(k)  k/sqrt(d)")
    for d in range(1, dmax + 1):
        if d % 2 == 0 or d % 3 == 0:
            continue
        for k, m, nmin in cycles_of_world(d, nstart):
            if k <= 2:
                continue
            h = log2(max(nmin, d))
            ratio = h / log2(k)
            new_k = k > best_k
            new_r = ratio < best_ratio - 1e-12
            if new_k or new_r:
                best_k = max(best_k, k)
                best_ratio = min(best_ratio, ratio)
                assert (2**k - 3**m) % d == 0 or gcd(nmin, d) != 1
                tag = ("K" if new_k else "") + ("R" if new_r else "")
                print(f"{d:6d} {k:6d} {m:6d} {nmin:8d}  {h:6.2f}  {ratio:6.3f}  {k / d**0.5:7.2f}  {tag}")


if __name__ == "__main__":
    main()
