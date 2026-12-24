"""Statistic: r = [Z^K:E_K]/(V prod N) against g, over path data, 3x+c cycles (reading i) and synthetic g>1 data."""
from __future__ import annotations

import os
import random
import sys
from math import gcd

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "p414-lap"))
from cycles import find_cycles  # noqa: E402
from index import formula, index_E, path_data  # noqa: E402

cases = []
for x0 in [27, 7, 9, 31, 63, 703, 97, 871]:
    for K in range(2, 9):
        a, As = path_data(x0, 1, K)
        if len(set(a)) == K:
            cases.append((f"path{x0}", a, As))
for c in [-1, -5, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 61, 65, 71, 73, 77, 91, 97, 101, 115, 125, 137, 151]:
    for cc, (xs, es) in find_cycles(c, 3000, 8):
        K = len(xs)
        if K >= 2 and es[0] == 1:
            xx, ee = xs * 2, es * 2
            cases.append((f"c{c}", [(xx[i] + c) // 2 for i in range(1, K + 1)], [sum(ee[:i]) for i in range(1, K + 1)]))
random.seed(7)
for _ in range(40):
    K = random.choice([2, 3, 4, 5])
    s = random.choice([2, 3, 4, 6, 8, 9, 12, 27])
    a = [5 + s * x for x in random.sample(range(0, 40), K)]
    As = sorted(random.sample(range(1, 2 * K + 4), K))
    cases.append((f"syn s={s}", a, As))
n = bad_inf = bad_chain = gt1 = three = topg = 0
for tag, a, As in cases:
    V, Np, g = formula(a, As)
    VN = V * Np
    iK, iInf = index_E(a, As, len(a)), index_E(a, As, len(a) + 2)
    n += 1
    bad_inf += iInf != VN
    if iK is None or iK % VN or (g * VN) % iK:
        bad_chain += 1
        print("CHAIN FAIL", tag, a, As, iK, VN, g)
        continue
    r = iK // VN
    gt1 += g > 1
    three += r % 3 == 0
    if r % 3 == 0: print("3|r", tag, a, As, "g=", g, "r=", r)
    topg += (r == g and g > 1)
print(f"cases {n}: E_(K+2)=VN fails {bad_inf}; chain fails {bad_chain}; g>1 in {gt1}; ratio=g>1 (top attained) {topg}; 3|ratio {three}")
