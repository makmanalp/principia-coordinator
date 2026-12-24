"""Check the explicit bounds of rhin_h0.py against exact values for some n (Pandoro449). Constants from the job log."""

from __future__ import annotations

import sys

sys.path.insert(0, "work/p449-rhin-h0")
from controls import Hn, forms  # noqa: E402
from mpmath import mp, mpf, log  # noqa: E402

A_PLUS = mpf("-1.5097597958309141072")
B_PLUS = mpf("2.8822958129738547964")
LOG_K = log(mpf("8.92120878454e-18"))
LOG_E_R = mpf("21.5707286304")
L12 = 7 * log(mpf(12))
for n in [30, 60, 100, 150, 202, 230, 260, 300]:
    mp.dps = 3 * n + 60
    h = Hn(n)
    cn, r1, r2, ok = forms(n, h)
    J1 = cn * log(mpf(3) / 2) + mpf(r1.numerator) / r1.denominator
    J2 = cn * log(mpf(4) / 3) + mpf(r2.numerator) / r2.denominator
    lj = max(log(abs(J1)), log(abs(J2)))
    ub_j = L12 + LOG_K + (n - 26) * A_PLUS
    lc = log(abs(cn))
    ub_c = L12 + B_PLUS * n
    lb_c = (
        L12 + (B_PLUS - mpf("1e-15")) * n - log(2 * n + 1) - LOG_E_R
        if n > 200
        else None
    )
    print(
        n,
        "logmax|J| =",
        mp.nstr(lj, 8),
        "<= ub",
        mp.nstr(ub_j, 8),
        lj <= ub_j,
        "| log|c_n| =",
        mp.nstr(lc, 8),
        "in [",
        mp.nstr(lb_c, 8) if lb_c is not None else "-",
        ",",
        mp.nstr(ub_c, 8),
        "]",
        lc <= ub_c and (lb_c is None or lc >= lb_c),
    )
