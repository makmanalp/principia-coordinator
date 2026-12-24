"""Numbers for the corollary beyond the table (K > 10^10499), certified enclosures (iv.py).

1. Size condition used for the constants: 7W + 2L <= 1e-9 M at K = 10^30 (and the left side grows like
   log K), with W <= log_3 K and L <= 3 log_3 K + 10.
2. The spacing hypothesis from Rhin's bound, as in n-f852573eba: hnum of `hsp_of_measure` with
   c = 3^(-13.3)/ln 2, mu = 13.3:  2 ln 2 + L (2 + ln K)/3 < K ln 2 * c / L^mu,  L <= (2+alpha) log_3 K + 4.
3. The bound on the next partial quotient: a_(n+1) > ln 2 * K^alpha - 2.
`python3 -I corollary.py`
"""
import os
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from iv import A, LN2, LN3, Iv  # noqa: E402

LN10 = Iv(10).ln()


def log10(v: Iv) -> Iv:
    return v.ln() / LN10


x30 = Iv(30) * LN10 / LN3
lhs = 7 * x30 + 2 * (3 * x30 + 10)
rhs = Iv(Fraction(1, 10**9)) * (2 * A - 3) * Iv(10**30)
print("1. 7W + 2L <=", float(lhs.hi), " against 1e-9 M >=", float(rhs.lo), lhs.hi < rhs.lo)

for alpha in (Fraction(3, 10), Fraction(3, 8)):
    for e in (10499, 20000):
        lnK = Iv(e) * LN10
        x = lnK / LN3
        L = Iv(2 + alpha) * x + 4
        left = 2 * LN2 + L * (2 + lnK) / 3
        # log10 of the right side: e + log10(ln 2 * 3^-13.3 / ln 2) - 13.3 log10 L
        right_log10 = Iv(e) - Iv(Fraction(133, 10)) * LN3 / LN10 - Iv(Fraction(133, 10)) * log10(L)
        aq_log10 = Iv(alpha) * Iv(e) + log10(LN2) - Iv(Fraction(1, 10**6))
        print(f"2. alpha = {alpha}, K = 10^{e}: L <= {float(L.hi):.0f}, log10(left) <= {float(log10(left).hi):.3f}, "
              f"log10(right) >= {float(right_log10.lo):.2f};  3. log10(ln2 K^alpha - 2) >= {float(aq_log10.lo):.2f}")
