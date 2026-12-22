"""Scan T_d for all d<=DMAX prime to 6: every cycle met by starts <= RMAX*d (and >= 2^16).
Own stdlib code (Dingus172). Output: one line per cycle: d min ratio S K Lambda E maxratio."""
from __future__ import annotations
import sys
from math import log, comb, gcd
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cyc import label_all  # noqa: E402

DMAX, RMAX = int(sys.argv[1]), int(sys.argv[2])
out = open(sys.argv[3], "w")
for d in range(1, DMAX + 1):
    if d % 2 == 0 or d % 3 == 0:
        continue
    _, cycles = label_all(d, max(RMAX * d, 1 << 14))
    for m, c in sorted(cycles.items()):
        S, K = len(c), sum(x % 2 for x in c)
        D = 2 ** S - 3 ** K
        assert D % d == 0 or gcd(D, d) > 1
        lam = S * log(2) - K * log(3)
        # E computed in logs to avoid overflow
        logE = log(comb(S, K)) - log(S) + log(d) - log(D)
        s1 = sum(1 / x for x in c)
        out.write(f"{d} {m} {m/d:.3f} {S} {K} {lam:.6g} {logE/log(2):.2f} {max(c)/d:.1f} {s1:.5g}\n")
    out.flush()
out.close()
