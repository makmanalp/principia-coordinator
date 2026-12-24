"""Stride lemma in the worlds 3x+d with d < 0 (controls w-1, w-5, w-7, w-11, w-13, w-139) and d = 5, 7, 233, 269, 1091.
stdlib: python3 -I neg_check.py"""
from __future__ import annotations

import os
import sys
from math import gcd

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stride_check import elists, stride_set


def cycles(d: int, xmax: int) -> list[tuple[list[int], list[int]]]:
    seen: dict[int, int] = {}
    out = []
    for seed in range(1, xmax + 1, 2):
        x, path = seed, []
        while x not in seen and x > 0 and x < 10 ** 30:
            seen[x] = seed
            path.append(x)
            y = 3 * x + d
            if y <= 0:
                x = -1
                break
            while y % 2 == 0:
                y //= 2
            x = y
        if x > 0 and seen.get(x) == seed and x in path:
            xs = path[path.index(x):]
            es = []
            for u in xs:
                y, e = 3 * u + d, 0
                while y % 2 == 0:
                    y //= 2
                    e += 1
                es.append(e)
            out.append((xs, es))
    return out


for d in (-1, -5, -7, -11, -13, -139, 5, 7, 233, 269, 1091):
    n = t = 0
    longest = 0
    for xs, es in cycles(d, 60000):
        K = len(xs)
        if K < 3:
            continue
        n += 1
        longest = max(longest, K)
        l = 0
        while 3 ** l <= max(xs):
            l += 1
        assert elists(es, l) == K
        for u in range(1, K):
            if gcd(u, K) == 1:
                c, cs = stride_set(es, u, l)
                t += 1
                assert K <= cs <= c * l, (d, xs[0], u)
    print(f"3x{d:+d}: cycles with K >= 3: {n} (longest K = {longest}), (cycle, unit) tests {t}, violations 0")
