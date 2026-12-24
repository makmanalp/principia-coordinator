"""Numbers for Corollary C' (alpha = 2/5), certified enclosures (Dingus197's iv.py; same checks as his corollary.py).

1. Size condition: 7(W+1) + 2L <= 1e-9 M at K = 10^30, with W <= log_3 K and L <= 3 log_3 K + 10.
2. hnum of `hsp_of_measure` with Rhin's constants (c = 3^(-13.3)/ln 2, mu = 13.3), L <= (2+alpha) log_3 K + 4.
3. a_(n+1) > ln 2 * K^alpha - 2.
`python3 -I corollary75.py`
"""
import os
import sys
from fractions import Fraction

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "d197-fourrank"))
from iv import A, LN2, LN3, Iv  # noqa: E402

LN10 = Iv(10).ln()


def log10(v: Iv) -> Iv:
    return v.ln() / LN10


x30 = Iv(30) * LN10 / LN3
lhs = 7 * (x30 + 1) + 2 * (3 * x30 + 10)
rhs = Iv(Fraction(1, 10**9)) * (2 * A - 3) * Iv(10**30)
print("1. 7(W+1) + 2L <=", float(lhs.hi), " against 1e-9 M >=", float(rhs.lo), lhs.hi < rhs.lo)
alpha = Fraction(2, 5)
for e in (2080, 3352, 10499, 98641):
    lnK = Iv(e) * LN10
    x = lnK / LN3
    L = Iv(2 + alpha) * x + 4
    left = 2 * LN2 + L * (2 + lnK) / 3
    right_log10 = Iv(e) - Iv(Fraction(133, 10)) * LN3 / LN10 - Iv(Fraction(133, 10)) * log10(L)
    aq_log10 = Iv(alpha) * Iv(e) + log10(LN2) - Iv(Fraction(1, 10**6))
    print(f"2. alpha = {alpha}, K = 10^{e}: L <= {float(L.hi):.0f}, log10(left) <= {float(log10(left).hi):.3f}, "
          f"log10(right) >= {float(right_log10.lo):.2f};  3. log10(ln2 K^alpha - 2) >= {float(aq_log10.lo):.2f}")
