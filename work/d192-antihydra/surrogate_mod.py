"""Surrogate calibration for the residue chi-square of invariant_check.py.

Consecutive residues of an H-orbit mod 4m are a Markov chain with two out-edges per state, so
the Pearson statistic is NOT chi-square distributed even for fair-coin parities.  Here the same
statistic is computed for orbits of random seeds with T random bits (by the parity bijection
their first T parities are i.i.d. fair), to give the honest null distribution, and for seed 8.
Stdlib only; fixed RNG seed.  Usage: python3 -I surrogate_mod.py [LOG2_T] [N_SURROGATES]
"""
from __future__ import annotations

import math
import random
import sys

MODS = [20, 100, 196]


def stats(seed: int, T: int) -> list[float]:
    M = math.lcm(*MODS)
    cnt = {m: [0] * m for m in MODS}
    h = seed
    for t in range(T):
        if t >= 64:
            x = h % M
            for m in MODS:
                cnt[m][x % m] += 1
        h += h >> 1
    out = []
    for m in MODS:
        n = T - 64
        exp = n / m
        c = sum((v - exp) ** 2 / exp for v in cnt[m])
        out.append((c - (m - 1)) / math.sqrt(2 * (m - 1)))
    return out


def main() -> None:
    lg = int(sys.argv[1]) if len(sys.argv) > 1 else 15
    ns = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    T = 1 << lg
    rng = random.Random(192)
    sur = [stats(rng.getrandbits(T + 64) | (1 << (T + 64)), T) for _ in range(ns)]
    z8 = stats(8, T)
    for i, m in enumerate(MODS):
        col = sorted(s[i] for s in sur)
        mean = sum(col) / ns
        sd = math.sqrt(sum((x - mean) ** 2 for x in col) / (ns - 1))
        rank = sum(1 for x in col if x < z8[i])
        print(f"mod {m:>3}, T = 2^{lg}: surrogate z mean {mean:+.2f}, sd {sd:.2f}, min {col[0]:+.2f}, max {col[-1]:+.2f} "
              f"(nominal chi2: mean 0, sd 1);  seed 8: z = {z8[i]:+.2f}, rank {rank}/{ns}")


if __name__ == "__main__":
    main()
