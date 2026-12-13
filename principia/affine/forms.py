"""Affine forms X + Y*t under the shortcut map T(n) = n/2 or (3n+1)/2.

A form is a pair (X, Y): the family of integers X + Y*t, t >= 0 (or t in Z_2).  While the slope Y is even, one shortcut
step is forced (its parity is the parity of X), so a form with Y = 2^i 3^j runs i forced steps (its *clock*) and lands on
its normal form a + 3^k t.  After that point (the *digit-split point*) each further step depends on one binary digit of t:
writing t = bit + 2 t' and stepping gives a new form in t'.

Own code (Cannoli4), distilled from work/sieve2k-pool/lib.py (Dingus33).  Stdlib only, exact integers.
"""
from __future__ import annotations

from typing import NamedTuple


def v2(n: int) -> int:
    """2-adic valuation of n != 0."""
    return (n & -n).bit_length() - 1


def sc(n: int) -> int:
    """one shortcut step on an integer."""
    return (3 * n + 1) >> 1 if n & 1 else n >> 1


class Normal(NamedTuple):
    """normal form a + 3^k t of a form, reached after `clock` forced steps with parities `word` (bit i = step i)."""
    a: int
    k: int
    clock: int
    word: int


def normal(a: int, s: int) -> Normal:
    """run the forced steps of the form a + s t (s = 2^i 3^j > 0); returns the normal form with clock and parity word."""
    if a < 0 or s <= 0:
        raise ValueError("form needs a >= 0 and slope > 0")
    clock = word = 0
    while s % 2 == 0:
        if a & 1:
            a, s = 3 * a + 1, 3 * s
            word |= 1 << clock
        a >>= 1
        s >>= 1
        clock += 1
    k = 0
    while s % 3 == 0:
        s //= 3
        k += 1
    if s != 1:
        raise ValueError("slope is not 2^i 3^j")
    return Normal(a, k, clock, word)


def T(a: int, s: int) -> tuple[int, int]:
    """normal form (const, k) of a + s t, the label key used everywhere."""
    n = normal(a, s)
    return n.a, n.k


def step_form(a: int, s: int, bit: int) -> tuple[int, int]:
    """one step of the form a + s u along digit `bit` of u (u = bit + 2u'); returns the form in u'."""
    a += bit * s
    s *= 2
    if a & 1:
        a, s = 3 * a + 1, 3 * s
    return a >> 1, s >> 1


def iterate(a: int, k: int, res: int, d: int) -> tuple[int, int]:
    """the vertex a + 3^k t on the class t = res mod 2^d after d digit steps: (const, k')."""
    s = 3 ** k
    for i in range(d):
        a += ((res >> i) & 1) * s
        if a & 1:
            a = (3 * a + 1) >> 1
            s *= 3
            k += 1
        else:
            a >>= 1
    return a, k


def parity_word(a: int, k: int, res: int, d: int) -> int:
    """parities (bit i = step i) of the d digit steps of a + 3^k t on t = res mod 2^d."""
    s, w = 3 ** k, 0
    for i in range(d):
        a += ((res >> i) & 1) * s
        if a & 1:
            w |= 1 << i
            a = (3 * a + 1) >> 1
            s *= 3
        else:
            a >>= 1
    return w


class Form(NamedTuple):
    """the family X + Y t."""
    X: int
    Y: int

    def at(self, t: int) -> int:
        return self.X + self.Y * t

    def normal(self) -> Normal:
        return normal(self.X, self.Y)

    def partner(self) -> "Form":
        """9f - 1, the second arm of a buyer or helper."""
        return Form(9 * self.X - 1, 9 * self.Y)

    def split(self, bit: int) -> "Form":
        """restrict t = bit + 2t' (no step)."""
        return Form(self.X + bit * self.Y, 2 * self.Y)
