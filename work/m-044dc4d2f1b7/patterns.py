"""Realized digit lists (window_cycle patterns) of random two-level words, and the Lemma C threshold.

Stdlib only. Usage: python3 -I patterns.py
"""

from __future__ import annotations

import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from words import random_word  # noqa: E402


def digit_lists(h: list[int], S: int, K: int, n: int) -> tuple[int, int]:
    rank = [(i * S) % K for i in range(K)]
    F = [0] * K
    for i in range(K):
        F[rank[i]] = 2 - h[i]
    Fx = F + [2 * F[0]]
    dF = [Fx[r + 1] - Fx[r] for r in range(K)]
    seen: set[tuple[int, ...]] = set()
    retained = 0
    for e in range(K):
        backs = [(e - m * S) % K for m in range(1, n + 1)]
        if (K - 1) in backs:
            continue
        retained += 1
        seen.add(tuple(dF[b] for b in backs))
    return retained, len(seen)


def main() -> None:
    # Lemma C: e^Lam - 1 < (q-1)^2/(2q), q = 2^(1/K), holds at Lam = 0.24/K^2
    for K in (10, 100, 10**4, 10**10):
        q = 2 ** (1 / K)
        lam = 0.24 / K**2
        print("LemmaC", K, math.expm1(lam) < (q - 1) ** 2 / (2 * q), (q - 1) ** 2 / (2 * q) * K**2)
    rng = random.Random(7)
    for S, K in ((485, 306), (24727, 15601)):
        lam = S * math.log(2) - K * math.log(3)
        D0 = (2 / 3) * (math.log(2) + 1 / K) / lam
        n0 = math.ceil(math.log(D0 + 1, 3))
        for p in (0.1, 0.3, 0.5):
            h = random_word(S, K, p, rng)
            row = []
            for n in sorted({n0 - 2, n0, n0 + 4}):
                r, P = digit_lists(h, S, K, n)
                row.append(f"n={n}: retained={r} lists={P} need<{(K - n) / (D0 / 3**n + n + 1):.0f}")
            print(f"S={S} K={K} D0(c=1)~{D0:.0f} n0={n0} p={p} ones={sum(h)} | " + " | ".join(row))
        # Sturmian h: h_i = [ {i*alpha} < 0.3 ] adjusted to the constraint by zeroing violations
        b = [((i + 1) * S) // K - (i * S) // K for i in range(K)]
        alpha = (math.sqrt(5) - 1) / 2
        h = [1 if (i * alpha) % 1 < 0.3 else 0 for i in range(K)]
        h[0] = 0
        for i in range(K):
            if b[i] == 1 and h[i] == 0:
                h[(i + 1) % K] = 0
        r, P = digit_lists(h, S, K, n0)
        print(f"  rotation-coded h (low complexity): ones={sum(h)} n0={n0} retained={r} lists={P}")


if __name__ == "__main__":
    main()
