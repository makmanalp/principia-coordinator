"""Brute force for x in B_L straight from the definition (n-4d24a8fc8d), with no source decomposition and no band.

For each d = a*2^k (a <= L, 3 ∤ a, k >= 1) and odd c in (0, d), put V = d*x + c (a dyadic rational n/2^e) and search
reversed words f_1..f_h (h <= HMAX) using the congruence form of legality:
    2^e * [ V*2^(F_m) - sum_{j<=m} 3^(j-1) 2^(F_m - F_j) ]  ==  0  (mod 3^m)   for every prefix m,
and the price d * 2^F < 3^h at the end.  Written independently of band.py (shares no code with it).

usage: python3 brute.py P I L HMAX   (x = P + 3^I / 2^s, s = ceil(I log2 3) - 3)
"""

from __future__ import annotations

import sys
from fractions import Fraction


def test_point(p: int, i: int, u: int = 1) -> Fraction:
    t = 0
    while 2**t < 3**i:
        t += 1
    return Fraction(p) + Fraction(u * 3**i, 2 ** (t - 3)) if t - 3 >= 0 else Fraction(p) + Fraction(u * 3**i * 2 ** (3 - t))


def has_word(num: int, e: int, d: int, hmax: int, hmin: int = 1) -> tuple[int, ...] | None:
    """Shortest... any legal cheap word from V = num/2^e; returns one word or None (DFS, depth <= hmax)."""
    best: list[tuple[int, ...]] = []

    def rec(m: int, F: int, S: int, word: tuple[int, ...]) -> bool:
        # word has length m, gap sum F, S = sum_{j<=m} 3^(j-1) 2^(F - F_j)
        if m > 0:
            mod = 3**m
            if (num * 2**F - (S << e)) % mod:
                return False
            if m >= hmin and d * 2**F < 3**m:
                best.append(word)
                return True
        if m == hmax:
            return False
        f = 1
        while d * 2 ** (F + f + (hmax - m - 1)) < 3**hmax:
            if rec(m + 1, F + f, (S << f) + 3**m, word + (f,)):
                return True
            f += 1
        return False

    rec(0, 0, 0, ())
    return best[0] if best else None


def member(p: int, i: int, L: int, hmax: int, hmin: int = 1, u: int = 1) -> list[tuple[int, int, int, tuple[int, ...]]]:
    x = test_point(p, i, u)
    out: list[tuple[int, int, int, tuple[int, ...]]] = []
    for a in range(1, L + 1):
        if a % 3 == 0:
            continue
        k = 1
        while (a << k) * 2**hmax < 3**hmax:  # price with F >= h needs d < (3/2)^h
            d = a << k
            for c in range(1, d, 2):
                V = d * x + c
                n, den = V.numerator, V.denominator
                e = den.bit_length() - 1
                assert den == 1 << e
                w = has_word(n, e, d, hmax, hmin)
                if w is not None:
                    out.append((a, k, c, w))
            k += 1
    return out


if __name__ == "__main__":
    P, I, L, H = (int(t) for t in sys.argv[1:5])
    hm = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    res = member(P, I, L, H, hm)
    print(f"p={P} i={I} L={L} hmax={H}: {len(res)} witnesses (a,k,c)")
    for r in res[:10]:
        print(r)
