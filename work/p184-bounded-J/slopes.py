"""Slope census of the clock-L neighbourhood of C(v)=2^67 v-17 for L <= 59 (stdlib).

For i <= L <= 67, T^i C(v) = 3^a_i 2^(67-i) v + e_i (e_i in the -17 cycle), whatever v is.
A neighbour y with T^j y = T^i C(v) along a word with b odd steps is
y = 2^(67-i+j) 3^(a_i-b) v + beta, so its slope relative to C(v) is
s = 2^(j-i) 3^(a_i-b).  Which words occur depends only on v mod 3^L.
A 'small' contact y < R(v) = 2^40*1184256*v holds for all large v in the class iff
s < theta = 1184256/2^27 (about 1/113.3) (equality is impossible: 257 is prime).
Pruning is sound: a depth-e descendant has slope >= s*(2/3)^e.
Usage: python3 -I slopes.py L trials seed  -> per random 3-adic class: min slope, #below theta.
"""
from __future__ import annotations

import random
import sys
from fractions import Fraction

THETA = Fraction(1184256, 2**27)


def T(x: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def census(v: int, L: int) -> tuple[Fraction, int, int, tuple[int, int, int, int]]:
    assert L <= 67
    Cv = 2**67 * v - 17
    z, a = [Cv], [0]
    for _ in range(L):
        x = z[-1]
        z.append(T(x))
        a.append(a[-1] + (x % 2))
    best = None
    bad = 0
    nodes = 0
    for i in range(L + 1):
        skip = z[i - 1] if i > 0 else None
        stack = [(z[i], 0, 0)]  # value, j, b
        while stack:
            y, j, b = stack.pop()
            nodes += 1
            s = Fraction(2**j * 3**a[i], 2**i * 3**b)
            if j > 0:
                if best is None or s < best[0]:
                    best = (s, i, j, b)
                if s < THETA:
                    bad += 1
            if j == L:
                continue
            e = L - j
            if s * Fraction(2**e, 3**e) > THETA:
                continue
            preds = [(2 * y, 0)]
            if y % 3 == 2:
                preds.append(((2 * y - 1) // 3, 1))
            for q, odd in preds:
                if j == 0 and q == skip:
                    continue
                stack.append((q, j + 1, b + odd))
    assert best is not None
    return best[0], bad, nodes, best[1:]


if __name__ == "__main__":
    L, trials, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed)
    nbad = 0
    mins = []
    for _ in range(trials):
        e = rng.randrange(1, 7)
        u = rng.getrandbits(4 * L + 40) | 1
        while u % 3 == 0:
            u += 2
        v = 3**e * u
        s, bad, nodes, where = census(v, L)
        mins.append(float(s))
        nbad += bad > 0
    mins.sort()
    print(f"L={L} trials={trials} classes_with_small_contact={nbad} "
          f"min_slope_over_classes={mins[0]:.5f} median={mins[len(mins)//2]:.4f} theta={float(THETA):.5f}")
