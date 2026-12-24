"""Sanity check (exact integers) of the all-K form of (F1): for sample K and d = floor(K^(1/11)),
the generic choice n = floor(log_3 K), k = floor(415037 (n-1) / 10^6), U = 2 d K^2 + 3,
L = least with 8U < 3^L, T = floor(46211 d K / 10^5) + 1 satisfies hnum of
TwoLevelNoCycleLam.no_two_level_cycle_lam.  Also prints the Rhin spacing margin
log10( K * ln2 * c / L^mu ) - log10( 2 ln 2 + L (2 + ln K)/3 ) with c = 3^-13.3 / ln 2, mu = 13.3.
The proof for all K >= 10^30 is the two-line estimate in the note; this only samples it.
"""
from __future__ import annotations

import math
import sys

sys.set_int_max_str_digits(0)


def iroot(x: int, r: int) -> int:
    lo, hi = 0, 1 << (x.bit_length() // r + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid**r <= x:
            lo = mid
        else:
            hi = mid - 1
    return lo


def ilog3(x: int) -> int:
    n = int(x.bit_length() / math.log2(3))
    while 3 ** (n + 1) <= x:
        n += 1
    while 3**n > x:
        n -= 1
    return n


for e in (20, 25, 30, 40, 100, 2000, 10499, 30000):
    for K in (10**e, 3 * 10**e + 7):
        d = iroot(K, 11)
        n = ilog3(K)
        k = 415037 * (n - 1) // 10**6
        U = 2 * d * K * K + 3
        L = ilog3(8 * U) + 1
        T = 46211 * d * K // 10**5 + 1
        N = 7**k * 3 ** (n - 2 * k)
        lhs = T * N + 3**n * (N * (n + 1) + 2 * L + n)
        hnum = lhs < 3**n * K
        ratio = (lhs * 10**6 // (3**n * K)) / 10**6
        lnK = e * math.log(10)
        rhin = (lnK + math.log(math.log(2)) - 13.3 * math.log(3) - math.log(math.log(2)) - 13.3 * math.log(L)) / math.log(10) \
            - math.log10(2 * math.log(2) + L * (2 + lnK) / 3)
        print(f"K ~ {K // 10**e}e{e}: n={n} k={k} L={L} log10 d={len(str(d)) - 1}  hnum={hnum}  lhs/rhs={ratio:.6f}  Rhin margin (decades)={rhin:.1f}")
