"""Dedicated checks for CONTROLS.md rows that are not a step map.

Row 3, rational-cycle integrality: a parity word w of length A with n ones (1 = the step (3x+d)/2, 0 = x/2) has
the unique rational fixed point x* = d P / (2^A - 3^n) of T_w.  The word is an integer cycle of 3x+d exactly when
(2^A - 3^n) / gcd(P, 2^A - 3^n) divides d, so any cycle criterion must reduce to this divisibility.
"""
from __future__ import annotations

from fractions import Fraction
from math import gcd


def rational_cycle(word, d=1):
    """word: string of 0/1.  Returns a dict: A, n, P, den = 2^A - 3^n, x (Fraction), integral, d_min, orbit check."""
    if d % 2 == 0 or d % 3 == 0:
        raise ValueError("d=%r: d must be an odd integer prime to 3" % (d,))
    if not word or set(word) - {"0", "1"}:
        raise ValueError("word: a nonempty 0/1 string")
    A, n = len(word), word.count("1")
    a, b = Fraction(1), Fraction(0)          # T_w(x) = a x + b, built for d = 1
    for bit in word:
        a, b = (3 * a / 2, (3 * b + 1) / 2) if bit == "1" else (a / 2, b / 2)
    den = 2 ** A - 3 ** n
    if den == 0:
        raise ValueError("2^A = 3^n: no fixed point")
    P = int(b * 2 ** A)                      # x* = d P / den
    x = Fraction(d * P, den)
    g = gcd(P, den)
    d_min = abs(den // g)
    # the T-orbit of x* (odd denominator, so parity is defined 2-adically) follows the word
    y, ok = x, True
    for bit in word:
        par = (y.numerator * pow(y.denominator, -1, 2)) % 2
        if str(par) != bit:
            ok = False
            break
        y = (3 * y + d) / 2 if par else y / 2
    ok = ok and y == x
    return {"word": word, "A": A, "n": n, "P": P, "den": den, "d": d, "x": str(x), "integral": x.denominator == 1,
            "d_min": d_min, "orbit_follows_word": ok}
