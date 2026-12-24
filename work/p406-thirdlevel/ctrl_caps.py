"""Broken-input controls for the section-4 thresholds: which cap epsilon does condition (1) allow per row?
The largest eps with (eps/6 + Lam)/ln2 + 2/10^a + 3l/10^12 < ||l log2 3|| for all l <= L. Floats suffice here
(margins are > 1e-9 relative); exact checks are in thresholds.py."""

import math
from decimal import Decimal, getcontext

getcontext().prec = 60
th = Decimal(3).ln() / Decimal(2).ln()
ln2 = math.log(2)
rows = [(10, 35, 5e-6), (15, 46, 5e-6), (20, 90, 5e-6), (40, 215, 5e-6), (100, 660, 1e-9), (310, 4205, 1e-9)]
for a, L, lam in rows:
    worst = min(float(abs(l * th - (l * th).to_integral_value())) - 2 / 10**a - 3 * l / 1e12 for l in range(1, L + 1))
    eps = 6 * (worst * ln2 - lam)
    print(f"row from 10^{a}, L={L}: condition (1) allows caps up to 6+{eps:.7f}")
for eps in (0.00026, 0.00027):
    dl = (eps / 6 + 1e-9) / ln2
    d665 = float(abs(665 * th - (665 * th).to_integral_value()))
    print(f"row 310..2000 with cap 6+{eps}: delta needed {dl:.8f}; ||665 log2 3|| = {d665:.10f};"
          f" (1) at l=665 {'holds' if d665 > dl + 3 * 665e-12 else 'FAILS'}")
print("row 100..310 with L=300 instead of 660: 3^300 > 4*B*10^310 ?", 3**300 * 100 > 702204 * 10**310)
print("row 10..15 with k=8 (n=18): k <= floor(0.414*17) ?", 8 <= math.floor(0.414 * 17))
