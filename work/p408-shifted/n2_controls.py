"""Broken-input / world controls for n-56b1ac5f3c sections 2-3. Stdlib. Pandoro408, 24 Dec 2026."""

from fractions import Fraction
from math import log

import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from n1_checks import odd_cycles  # noqa: E402


def b_seq(K: int, S: int, t: int, n: int) -> list[int]:
    return [((t + i + 1) * S) // K - ((t + i) * S) // K for i in range(n)]


def count(b: list[int], tops: set[int], n: int) -> int:
    cnt = {h: 1 for h in ((2,) if 0 in tops else (0, 1))}
    for i in range(n - 1):
        allowed = (2,) if i + 1 in tops else (0, 1)
        new: dict[int, int] = {}
        for h, c in cnt.items():
            for h1 in allowed:
                if h1 <= h + b[i] - 1:
                    new[h1] = new.get(h1, 0) + c
        cnt = new
    return sum(cnt.values())


def misplaced_top() -> None:
    """Broken input: put the third level at an interior date that fails the phase test."""
    K, S = 665, 1054
    seen: dict[tuple[int, ...], Fraction] = {}
    for t in range(K):
        b = b_seq(K, S, t, 9)
        key = tuple(b[2:6])
        base = count(b, set(), 9)
        r = Fraction(count(b, {4}, 9), base)
        seen.setdefault(key, r)
    print("third level at date 4 of a 9-date window; clocks b_2..b_5 -> ratio to no-top count:")
    for k, r in sorted(seen.items()):
        print("  ", k, r, "(potential-top pattern)" if k == (2, 2, 1, 2) else "")


def worlds() -> None:
    """World transfer: in 3x+c, 2^S = prod(3 + c/x_i), so Lambda <= cK/(3m) (c-dependent); list cycles with
    shortcut peak ratio M/m <= 6.15, M = (3P+c)/2, and compare log K / log P with 1/1.88."""
    print("\n3x+c cycles with M/m <= 6.15 (K>=2): c, K, P, m, M/m, Lambda, cK/(3m), log K/log P")
    for c in [5, 7, 11, 13, 17, 23, 29, 31, 37, 41, 47, 53, 59, 61, 233, 269]:
        for cyc in odd_cycles(c, 3000 if c < 100 else 20000):
            K = len(cyc)
            if K < 2:
                continue
            P, m = max(cyc), min(cyc)
            S = 0
            for x in cyc:
                y = 3 * x + c
                S += (y & -y).bit_length() - 1
            M = (3 * P + c) / 2
            if M / m <= 6.15:
                lam = S * log(2) - K * log(3)
                print(f"  {c:4d} {K:3d} {P:7d} {m:6d} {M/m:.3f} {lam:.4f} {c*K/(3*m):.4f} {log(K)/log(P):.3f}")


if __name__ == "__main__":
    misplaced_top()
    worlds()
