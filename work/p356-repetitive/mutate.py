"""Negative controls (deliberately broken statements must be rejected) and K_0 tables. Pandoro356."""

from __future__ import annotations

import bisect
import math
import sys

sys.path.insert(0, "<repo>/work/p356-repetitive")
from rep import KAPPA, GAMMA, G_of, all_cycles, levels  # noqa: E402

# 1. congruence mod 2^(L+1) instead of 2^L, on the G-witness of every cycle of 3x+d, d < 200
bad = tot = 0
first = None
for d in range(1, 200, 2):
    if d % 3 == 0:
        continue
    for v, X in all_cycles(d, 60 * d + 3000):
        if len(v) < 2:
            continue
        G, (t1, t2, L) = G_of(v)
        tot += 1
        if (X[t1] - X[t2]) % 2 ** (L + 1) != 0:
            bad += 1
            first = first or (d, X[0], t1, t2, L, X[t1] - X[t2])
print("mutation 2^(L+1): rejected on", bad, "of", tot, "witnesses; first", first)

# 2. count lemma with +1 instead of -1: |Z_H| >= H/kappa + H + 1, on one-circuit words 1^a 0^b (levels only)
viol = None
for a in range(2, 40):
    b = math.ceil(a * math.log2(3)) - a
    while (a * math.log2(3) - (a + b)) >= 0:
        b += 1
    v = [1] * a + [0] * b
    A = sorted(levels(v))
    for H10 in range(1, 10 * a):
        H = H10 / 10
        Z = bisect.bisect_left(A, H)
        if max(A) >= H and Z < H / KAPPA + H + 1:
            viol = viol or (a, b, H, Z, round(H / KAPPA + H + 1, 2))
print("mutation count +1: first violation (a,b,H,|Z|,bound)", viol)

# 3. K_0 for Corollary 3 (global complexity <= alpha L + beta) with mu* = 14.3 log2 K + 12.72
for alpha, beta in [(1, 1), (1.5, 2), (2, 2), (2.5, 2), (2.7, 2)]:
    K = 2
    while True:
        mu = 14.3 * math.log2(K) + 12.72
        L = math.ceil((GAMMA * mu + beta + 1) / (GAMMA - alpha)) + 1
        if alpha * L + beta < K:
            break
        K += 1
    print(f"Cor3 alpha={alpha} beta={beta}: K_0 = {K} (L* = {L})")
