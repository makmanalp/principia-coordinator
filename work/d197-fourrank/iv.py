"""Tiny interval arithmetic on decimal.Decimal (stdlib).  +, -, *, / use directed rounding; ln and exp
are correctly rounded to nearest in `decimal` (documented), and are widened here by 1e-44 relative
plus 1e-44 absolute at 50 digits, far above half a unit in the last place."""
from __future__ import annotations

from decimal import ROUND_CEILING, ROUND_FLOOR, Context, Decimal
from fractions import Fraction

PREC = 50
DN = Context(prec=PREC, rounding=ROUND_FLOOR)
UP = Context(prec=PREC, rounding=ROUND_CEILING)
NE = Context(prec=PREC)
PAD = Decimal(10) ** -44


class Iv:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if isinstance(lo, Iv):
            self.lo, self.hi = lo.lo, lo.hi
            return
        if isinstance(lo, Fraction):
            assert hi is None
            self.lo = DN.divide(Decimal(lo.numerator), Decimal(lo.denominator))
            self.hi = UP.divide(Decimal(lo.numerator), Decimal(lo.denominator))
            return
        if hi is None:
            hi = lo
        assert not isinstance(lo, float) and not isinstance(hi, float)
        self.lo = DN.create_decimal(lo)
        self.hi = UP.create_decimal(hi)
        assert self.lo <= self.hi

    def __repr__(self) -> str:
        return f"[{float(self.lo):.12g}, {float(self.hi):.12g}]"

    def __add__(self, o):
        o = Iv(o)
        return Iv(DN.add(self.lo, o.lo), UP.add(self.hi, o.hi))

    __radd__ = __add__

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __sub__(self, o):
        o = Iv(o)
        return Iv(DN.subtract(self.lo, o.hi), UP.subtract(self.hi, o.lo))

    def __rsub__(self, o):
        return Iv(o) - self

    def __mul__(self, o):
        o = Iv(o)
        los = [DN.multiply(a, b) for a in (self.lo, self.hi) for b in (o.lo, o.hi)]
        his = [UP.multiply(a, b) for a in (self.lo, self.hi) for b in (o.lo, o.hi)]
        return Iv(min(los), max(his))

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = Iv(o)
        assert o.lo > 0 or o.hi < 0
        los = [DN.divide(a, b) for a in (self.lo, self.hi) for b in (o.lo, o.hi)]
        his = [UP.divide(a, b) for a in (self.lo, self.hi) for b in (o.lo, o.hi)]
        return Iv(min(los), max(his))

    def __rtruediv__(self, o):
        return Iv(o) / self

    def ln(self):
        assert self.lo > 0
        a, b = NE.ln(self.lo), NE.ln(self.hi)
        return Iv(DN.subtract(a, UP.add(UP.multiply(abs(a), PAD), PAD)), UP.add(b, UP.add(UP.multiply(abs(b), PAD), PAD)))

    def exp(self):
        a, b = NE.exp(self.lo), NE.exp(self.hi)
        return Iv(DN.multiply(a, DN.subtract(Decimal(1), PAD)), UP.multiply(b, UP.add(Decimal(1), PAD)))

    def pow(self, e):
        """self ** e for self > 0."""
        return (Iv(e) * self.ln()).exp()

    def upper(self):
        return Iv(self.hi)

    def lower(self):
        return Iv(self.lo)


LN3 = Iv(3).ln()
LN2 = Iv(2).ln()
A = LN3 / LN2          # log_2 3


def log3(x) -> Iv:
    return Iv(x).ln() / LN3


def hull(a: Iv, b: Iv) -> Iv:
    return Iv(min(a.lo, b.lo), max(a.hi, b.hi))
