"""Explicit compatible objects (Pandoro257, m-9a22be99f653).

periodic: the word (2, H-1, 1^k) repeated K times, full exact check of every launch; prints the 2-adic limit,
          the rational x* = sum_i 3^(n-1-i) 2^(E_i) / (2^E - 3^n) fixed by the period's affine map.
rising  : heights H_i = H0 + d*i (skipping H with H-1 or H-2 in a forbidden list is NOT done: we report what
          the exact check says), k_i = ceil(u H_i); full exact check of every launch of the K-excursion trunk;
          prints the nested residues x_K mod 2^64 of the least positive integer realising 1^k0 + trunk.

python3 -I infinite.py periodic H k K
python3 -I infinite.py rising H0 d u K
"""

from __future__ import annotations

import math
import os
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from chain import cap_memory, full_check  # noqa: E402


def realise(word: list[int]) -> tuple[int, int]:
    """Least odd positive x whose first len(word) Syracuse exponents are `word` (checked by replay); (x, 2^(E+1))."""
    E, n = sum(word), len(word)
    s = sum(3 ** (n - 1 - i) * 2 ** sum(word[:i]) for i in range(n))
    # T^n(x) = (3^n x + s)/2^E is an odd integer iff 3^n x + s = 2^E (mod 2^(E+1))
    M = 2 ** (E + 1)
    x = ((2**E - s) * pow(3**n, -1, M)) % M
    z = x
    for e in word:  # replay
        z = 3 * z + 1
        assert z % 2**e == 0 and (z >> e) % 2 == 1
        z >>= e
    return x, M


def main() -> None:
    cap_memory()
    mode = sys.argv[1]
    if mode == "periodic":
        H, k, K = (int(v) for v in sys.argv[2:5])
        cuts = full_check([(H, k)] * K)
        w = [2, H - 1] + [1] * k
        n, E = len(w), sum(w)
        s = sum(3 ** (n - 1 - i) * 2 ** sum(w[:i]) for i in range(n))
        xs = Fraction(s, 2**E - 3**n)
        y = xs
        for e in w:
            y = (3 * y + 1) / 2**e
        print(
            f"periodic (H={H}, k={k}) x {K}: undercuts {len(cuts)}; period n={n}, E={E}, 3^n>2^E: {3**n > 2**E}"
        )
        print(
            f"   x* = {xs.numerator}/{xs.denominator}  (= {float(xs):.6g}); returns to itself: {y == xs}"
        )
    else:
        H0, d = int(sys.argv[2]), int(sys.argv[3])
        u = float(sys.argv[4])
        K = int(sys.argv[5])
        # skip heights killed by a single letter: H-1 or H-2 in M (n-460da2f791, m <= 800), or H in {28, 70}
        M = {
            5,
            11,
            15,
            19,
            29,
            47,
            63,
            79,
            83,
            89,
            99,
            117,
            119,
            145,
            167,
            185,
            195,
            221,
            291,
            327,
            357,
            363,
        }
        bad = {m + 1 for m in M} | {m + 2 for m in M} | {28, 70}
        hs: list[int] = []
        for i in range(K):
            h = max(H0 + d * i, hs[-1] + 1 if hs else 0)
            while h in bad:
                h += 1
            hs.append(h)
        spec = [(h, math.ceil(u * h)) for h in hs]
        cuts = full_check(spec)
        print(f"rising H0={H0} d={d} u={u} K={K}: heights {[h for h, _ in spec]}")
        print(
            f"   undercuts (launch, excursion, pos, gain): {[(c.launch, c.at_exc, c.pos, c.gain) for c in cuts]}"
        )
        k0 = spec[0][1]
        for KK in (K // 3, 2 * K // 3, K):
            word = [1] * k0
            for H, k in spec[:KK]:
                word += [2, H - 1] + [1] * k
            x, M = realise(word)
            print(
                f"   K={KK}: least start x_K has {x.bit_length()} bits, x_K mod 2^64 = {x % 2**64}"
            )


if __name__ == "__main__":
    main()
