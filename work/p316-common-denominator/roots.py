"""Rows by n mod 4 and odd-chain lengths at fixed d (Pandoro316, own stdlib code). Usage: python3 roots.py d k"""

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

    cnt = [0, 0, 0, 0]
    chain: dict[int, int] = {}
    for n in range(1 << k, 1 << (k + 1)):
        if gcd(n, d) != 1:
            continue
        if g(n) == 1 and g(3 * n + 2 * d) == 2:
            cnt[n & 3] += 1
            i, x = 0, n
            while x & 1:
                x = (3 * x + d) >> 1
                i += 1
            chain[i] = chain.get(i, 0) + 1
            assert x & 3 == 0 and g(x) == 1 and g(3 * x + 2 * d) == 2
    tot = sum(cnt)
    print(f"d={d} k={k}: rows {tot}; by n mod 4 {cnt}; odd steps to the root (i: rows) {sorted(chain.items())}")


if __name__ == "__main__":
    main()
