"""Controls for the (W)/complexity statements: Prop C words and Knight's balanced word in their own worlds,
3x-1 cycles (d < 0). Pandoro356."""

from __future__ import annotations

import math
import sys

sys.path.insert(0, "<repo>/work/p356-repetitive")

from rep import (all_cycles, beatty_gaps, check_cycle, cycle_in_own_world, levels, G_of, word_from_gaps, step)


def rotate_to_min(v: list[int], X: list[int]) -> tuple[list[int], list[int]]:
    i = X.index(min(X))
    return v[i:] + v[:i], X[i:] + X[:i]


def propc() -> None:
    for S, K, af, c in [(65, 41, 0.7, 6), (485, 306, 0.8, 8), (485, 306, 0.95, 10), (485, 306, 0.5, 12),
                        (2549, 1608, 0.9, 12)]:
        a = af * (math.log2(3) - 1)
        v = word_from_gaps(beatty_gaps(a, c, K, S))
        d, X = cycle_in_own_world(v)
        v2, X2 = rotate_to_min(v, X)
        assert v2 == v, "word not read from its minimum"
        check_cycle(v2, X2, d, f"PropC({S},{K},a={af}k,c={c})")


def knight() -> None:
    for S, K in [(8, 5), (65, 41), (485, 306)]:
        v = [((i + 1) * K) // S - (i * K) // S for i in range(S)]
        d, X = cycle_in_own_world(v)
        v2, X2 = rotate_to_min(v, X)
        check_cycle(v2, X2, d, f"Knight/balanced({S},{K})")


def minus_one() -> None:
    for v, X in all_cycles(-1, 2000):
        S, K = len(v), sum(v)
        A = levels(v)
        lam = S - K * math.log2(3)
        G, wit = G_of(v, A)
        print("w-1", X[0], "S,K", S, K, "lam", round(lam, 3), "G", round(G, 3), "mu", round(math.log2(X[0]) + lam, 3),
              "G<mu", G < math.log2(X[0]) + lam)


if __name__ == "__main__":
    propc()
    knight()
    minus_one()
