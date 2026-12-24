"""Bernstein-type certificate for 3*4^13*|P(x)| <= x^13 on [8,12], P = (x-8)^5 (x-9)^7 (x-10)^2 (x-12)^12.

On [l, r] with sign s of P, put u = x - l, v = r - x (both >= 0 on the interval).  Then
(r-l)^26 * (x^13 - 3*4^13*s*P(x)) = sum_i c_i u^i v^(26-i) as a polynomial identity in x,
using (r-l) x = l v + r u and (r-l)(x-a) = (l-a) v + (r-a) u.  All c_i >= 0 proves the bound.
Stdlib only, exact integers.
"""
from fractions import Fraction
import sys

ROOTS = [(8, 5), (9, 7), (10, 2), (12, 12)]


def pmul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def ppow(a: list[Fraction], m: int) -> list[Fraction]:
    out = [Fraction(1)]
    for _ in range(m):
        out = pmul(out, a)
    return out


def cert(l: Fraction, r: Fraction, s: int) -> list[Fraction]:
    # polynomials in u with v = 1 (homogeneous degree 26, coefficient of u^i v^(26-i))
    lin = lambda a: [l - a, r - a]  # (l-a) v + (r-a) u
    x13 = pmul(ppow([l, r], 13), ppow([Fraction(1), Fraction(1)], 13))  # (lv+ru)^13 (u+v)^13
    p = [Fraction(1)]
    for a, m in ROOTS:
        p = pmul(p, ppow(lin(Fraction(a)), m))
    k = 3 * 4**13 * s
    return [x13[i] - k * p[i] for i in range(27)]


def main() -> None:
    cuts = [Fraction(c) for c in sys.argv[1].split(",")] if len(sys.argv) > 1 else None
    pieces = []
    for (l, r) in zip(cuts, cuts[1:]):
        mid = (l + r) / 2
        s = -1 if mid < 9 else 1
        c = cert(l, r, s)
        bad = [i for i, x in enumerate(c) if x < 0]
        pieces.append((l, r, s, bad, min(c)))
        print(f"[{l},{r}] sign {s:+d}: negative coeffs at {bad}")
    print("ALL OK" if all(not p[3] for p in pieces) else "FAIL")


if __name__ == "__main__":
    main()
