"""Convergents of log_2 3 with alpha_n >= THR, where |Lambda_n| = q_n^(-(1+alpha_n)), by side.

python3 -I alpha_table.py cf_log2_3.txt [THR=0.09]
"""

from __future__ import annotations

import math
import sys

a = [int(x) for x in open(sys.argv[1]).read().split()]
thr = float(sys.argv[2]) if len(sys.argv) > 2 else 0.09
L2 = math.log(2)
q0, q1 = 0, 1  # q_(n-1), q_n
rows = []
N = len(a) - 60
for n in range(N):
    z = 0.0  # zeta_(n+1) from the next 40 partial quotients
    for k in range(n + 40, n, -1):
        z = a[k] + (1 / z if z else 0.0)
    lq = math.log(q1)
    lnlam = math.log(L2) - (lq + math.log(z + q0 / q1))  # |Lambda_n| = ln2 / (zeta q_n + q_(n-1))
    rows.append((n, -lnlam / lq - 1 if q1 > 1 else float("nan"), a[n + 1], lq / math.log(10)))
    q0, q1 = q1, a[n + 1] * q1 + q0
for side, par in (("+ (S/K above log_2 3, odd n)", 1), ("- (below, even n)", 0)):
    big = [(n, round(al, 4), an, round(l10, 1)) for n, al, an, l10 in rows if n % 2 == par and n >= 5 and al >= thr]
    print("side", side, f": n >= 5 with alpha_n >= {thr} as (n, alpha_n, a_(n+1), log10 q_n):")
    print("  ", big)
print("convergents scanned:", N, " log10 of the last q_n:", round(rows[-1][3], 1))
