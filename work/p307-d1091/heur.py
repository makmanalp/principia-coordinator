#!/usr/bin/env python3
"""Pandoro307: arithmetic of the 'k ~ 10^25' heuristic (when survivors flip the sign of P_k in 3x+1091).
Model (Hoped, not proved): per row of G_k, typical rows contribute E[F]*L/64 with E[F] = -64 (fair parity),
L = min(N, log2(r)/0.2075) (drift -0.2075 bits per step), r = min(H, R) (tau = 0 while v < H <= R);
survivor rows (share s of rows; second basin) sit on the 130-cycle: mean F per block Fc = 181.17 for N/64 blocks.
N = c_N * k^(1/3) (c_N = 1, or 1/2 if tau uses up M/2). Sign flip when s*Fc*N/64 > (1-s)*L.
"""

from __future__ import annotations

import math


def flip_k(s: float, Fc: float, cN: float) -> float:
    lo, hi = 1.0, 400.0  # log2 k
    for _ in range(200):
        x = (lo + hi) / 2
        k = 2.0**x
        N = cN * k ** (1 / 3)
        logr = min(k**0.25, 100 * math.log2(k))
        L = min(N, logr / (1 - 0.5 * math.log2(3)))
        if s * Fc * N / 64 > (1 - s) * L:
            hi = x
        else:
            lo = x
    return 2.0**hi


for s in (1.0e-4, 1.4e-4, 2.0e-4):
    for cN in (1.0, 0.5):
        print(f"s={s:.1e} N={cN}*M: sign flip at k ~ {flip_k(s, 181.17, cN):.2e}")
print("literal: M = ceil(k^(1/3)) < 64 for k <= 63^3 =", 63**3, "-> m_n = 0 and P_k = 0 identically")
