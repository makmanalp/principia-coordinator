"""alpha_n defined by |Lambda_n| = q_n^-(1+alpha_n); the leftover of n-f892b33831 needs alpha_n >= 2/5
(up to the constant).  Prints the record values by side and range.  Usage: python3 -I alpha_scan.py cf_log2_3.txt"""
from __future__ import annotations

import math
import sys
from fractions import Fraction


def main() -> None:
    a = list(map(int, open(sys.argv[1]).read().split()))
    n_terms = len(a) - 45
    p0, q0, p1, q1 = 1, 0, a[0], 1
    rows = []
    for n in range(n_terms):
        if n > 0:
            p0, q0, p1, q1 = p1, q1, a[n] * p1 + p0, a[n] * q1 + q0
        z = Fraction(a[n + 41])
        for k in range(n + 40, n, -1):
            z = a[k] + 1 / z
        lq = math.log(q1)
        if lq == 0:
            continue
        # |Lambda| = ln2/(q (zeta + q0/q1))
        alpha = (math.log(float(z) + float(Fraction(q0, q1))) - math.log(math.log(2))) / lq
        rows.append((alpha, n, a[n + 1], lq / math.log(10)))
    for lo in (5, 14, 30, 100, 1000):
        for par, name in ((1, "+"), (0, "-")):
            best = sorted(r for r in rows if r[1] >= lo and r[1] % 2 == par)[-3:][::-1]
            print(f"n>={lo} side {name}: top alpha_n:", [(round(al, 4), n, an, f"log10K={lk:.1f}") for al, n, an, lk in best])
    print("partial quotients >= 1000:", [(n + 1, a[n + 1]) for n in range(n_terms) if a[n + 1] >= 1000])


if __name__ == "__main__":
    main()
