"""Pandoro344: unit worlds with long balanced cycles (CONTROLS row 40) against the part-19 chain.

World 3x+D, D = 2^S0 - 3^K0, has the balanced cycle (Christoffel gap word) of shape (S0,K0).
Set rho = S0/K0 (its own ratio), X = its minimum, and run every inequality of control19
with n = 42 (and n = 20) and the note's (eta,tau,gamma) rows. The final bound sumK/K0 <= T/B
must come out >= 1 here, since this cycle exists.
Run: python3 -I worlds19.py
"""
from __future__ import annotations

import math
import sys

sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from control19 import gaps, run  # noqa: E402


def balanced_cycle(S: int, K: int) -> tuple[int, list[int]]:
    d = 2**S - 3**K
    e = [-(-(i + 1) * S // K) + ((i * S) // K) * 0 - (-(-i * S // K)) for i in range(K)]
    e = [math.ceil((i + 1) * S / K) - math.ceil(i * S / K) for i in range(K)]
    e = [-((-(i + 1) * S) // K) + ((-i * S) // K) for i in range(K)]
    assert sum(e) == S and all(v >= 1 for v in e)
    s, acc = [], 0
    for v in e:
        s.append(acc)
        acc += v
    x0 = sum(3 ** (K - 1 - i) * 2 ** s[i] for i in range(K))
    cyc, x = [], x0
    for _ in range(K):
        cyc.append(x)
        z = 3 * x + d
        while z % 2 == 0:
            z //= 2
        x = z
    assert x == x0
    k = cyc.index(min(cyc))
    return d, cyc[k:] + cyc[:k]


for S0, K0 in ((65, 41), (485, 306)):
    d, cyc = balanced_cycle(S0, K0)
    lam0 = S0 * math.log(2) - K0 * math.log(3)
    P = d * K0 / (3 * lam0)
    m = min(cyc)
    print(f"== world 3x+(2^{S0}-3^{K0}): balanced cycle K={K0} min=2^{math.log2(m):.2f} min/P={m / P:.6f}")
    xf = m / P * (1 - 1e-12)
    for n in (20, 42):
        if n >= K0:
            continue
        params = [(1.86, 0.29, 0.49), (2.40, 0.22, 0.55), (2.92, 0.17, 0.58), (2.96, 0.16, 0.59), (3.0, 0.15, 0.6)]
        run(S0, K0, n, xf, d, [p for p in params if p[2] < xf], {d: [(cyc, gaps(cyc, d))]})
