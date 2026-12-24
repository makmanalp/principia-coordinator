"""n-0ba9e49bad (1) on real 3x+c cycles: m K^{3/2}/(128 sqrt B) <= beta_m <= m beta_1, plus a >= m S (sec. 2)."""
from __future__ import annotations

import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "p414-lap"))
from cycles import find_cycles  # noqa: E402
from lap import centres, v2  # noqa: E402
from orders import beta_m  # noqa: E402

kmax = int(sys.argv[1])
ms = [int(t) for t in sys.argv[2].split(",")]
CS = [-1, -5, -17, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59, 61, 65, 67, 71, 73, 77,
      79, 83, 85, 91, 95, 97, 101, 103, 115, 125, 137, 151, 161, 181, 187, 205, 211, 227, 233, 247]
found = []
for c in CS:
    found += find_cycles(c, 6000, 30)
n_ok = n_all = 0
for c, (xs, es) in sorted(found, key=lambda t: len(t[1][0])):
    K = len(xs)
    if es[0] != 1 or K > kmax:
        continue
    xx, ee = xs * 3, es * 3
    S = sum(es)
    B = max([1] + [v2(xx[i] - xx[j]) for i in range(1, K + 1) for j in range(i + 1, K + 1)])
    disp = centres(xx, ee, c, K)
    sumA = sum(sum(ee[:j]) for j in range(1, K + 1))
    bs = {}
    for m in ms:
        N = 3 * m * sumA + 64
        while True:
            try:
                bs[m] = beta_m(disp, m, m * K, N)[0]
                break
            except RuntimeError:
                N *= 2
    ok = all(m * K**1.5 / (128 * math.sqrt(B)) <= bs[m] <= m * bs[1] and bs[m] >= m * S for m in ms)
    n_all += 1
    n_ok += ok
    print(f"c={c} K={K} S={S} B={B} xmin={xs[0]} beta={[bs[m] for m in ms]} lower={[round(m*K**1.5/(128*math.sqrt(B)),2) for m in ms]} "
          f"beta_m/m={[round(bs[m]/m,2) for m in ms]} ok={ok}", flush=True)
print(f"cycles {n_all}, all bounds hold in {n_ok}")
