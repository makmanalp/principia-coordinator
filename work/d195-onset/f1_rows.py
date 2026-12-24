"""Exact-integer check that the landed row theorem covers every two-level shape with
10^2000 <= K <= 10^10499 (stdlib).  Usage: python3 -I f1_rows.py CF_FILE [d n k L]

It checks, in the integer forms used by the landed TwoLevelRange4 (hnum_of4, small_of4, chk4,
hsp_of_spacing), the hypotheses of TwoLevelNoCycleLam.no_two_level_cycle_lam for
(d, n, k, L) = (12000, 86, 35, 44030), K0 = 10^2000, Kmax = 10^10499, U = B = 3^(L-10):

 C1  d*K*Lambda >= 1 for every (K, S) with Lambda > 0 in the range:
       max over odd n with q_n <= Kmax of (a_(n+1) + 2) < d * ln2_lo,  and  2 < d * ln2_lo
       (Legendre for the shapes that are not multiples of a convergent).
 C2  10^6 k <= 415037 (n - 1)          (k <= (n-1)(2 - sigma), sigma < 1.584963)
 C3  46211 d N < 10^5 3^n,  N = 7^k 3^(n-2k)
 C4  10^5 N + 10^5 3^n (N (n+1) + 2L + n) + 46211 d N K0 < 10^5 3^n K0
 C5  2 d Kmax^2 + 2 < 3^(L-10)          (then 3^K U^K < 2^S (U-2)^K, and 8U < 3^L)
 C6  for 1 <= l <= L: floor(l p12/q12) = floor(l p13/q13) = m, and
       l p12/q12 - m > 10^-6,  m + 1 - l p13/q13 > 10^-6     (p12/q12 < log_2 3 < p13/q13)
 C7  2 ln 2 + L (2 + ln Kmax)/3 < K0 ln 2 * 10^-6
 Then hnum itself is re-evaluated at K = K0 and K = Kmax with T = floor(46211 d K / 10^5) + 1.
"""
from __future__ import annotations

import sys
from fractions import Fraction

sys.set_int_max_str_digits(0)


def main() -> None:
    a = [int(t) for t in open(sys.argv[1]).read().split()]
    d, n, k, L = (int(t) for t in sys.argv[2:6]) if len(sys.argv) > 5 else (12000, 86, 35, 44030)
    K0, Kmax = 10**2000, 10**10499
    p = [a[0], a[0] * a[1] + 1]
    q = [1, a[1]]
    for i in range(2, len(a)):
        p.append(a[i] * p[-1] + p[-2])
        q.append(a[i] * q[-1] + q[-2])
    N_cert = len(a) - 1  # cfcheck.py certifies a_0..a_20528
    ln2_lo = Fraction(6931, 10000)  # ln 2 = 0.693147...
    ok = True

    odd = [nn for nn in range(1, N_cert, 2) if q[nn] <= Kmax]
    assert q[odd[-1] + 2] > Kmax and odd[-1] + 1 <= N_cert
    worst = max(odd, key=lambda nn: a[nn + 1])
    c1 = (a[worst + 1] + 2) < d * ln2_lo and 2 < d * ln2_lo
    print(f"C1 {c1}: max a_(n+1)+2 = {a[worst + 1] + 2} at odd n = {worst} (q_n ~ 10^{len(str(q[worst])) - 1});"
          f" d ln2 > {float(d * ln2_lo):.1f}; last odd n with q_n <= Kmax: {odd[-1]}")
    ok &= c1
    c2 = 10**6 * k <= 415037 * (n - 1)
    print("C2", c2)
    ok &= c2
    Nn = 7**k * 3 ** (n - 2 * k)
    c3 = 46211 * d * Nn < 10**5 * 3**n
    print("C3", c3, "ratio 46211 d N / (10^5 3^n) =", float(Fraction(46211 * d * Nn, 10**5 * 3**n)))
    ok &= c3
    c4 = 10**5 * Nn + 10**5 * 3**n * (Nn * (n + 1) + 2 * L + n) + 46211 * d * Nn * K0 < 10**5 * 3**n * K0
    print("C4", c4)
    ok &= c4
    c5 = 2 * d * Kmax**2 + 2 < 3 ** (L - 10)
    c5min = 2 * d * Kmax**2 + 2 < 3 ** (L - 11)
    print("C5", c5, "(still true with L-1:", c5min, ")")
    ok &= c5
    p12, q12, p13, q13 = p[12], q[12], p[13], q[13]
    assert p12 * q13 < p13 * q12 and L < q12
    worst_lo = worst_hi = None
    c6 = True
    for l in range(1, L + 1):
        m = l * p12 // q12
        if m != l * p13 // q13:
            c6 = False
            break
        lo = Fraction(l * p12, q12) - m
        hi = m + 1 - Fraction(l * p13, q13)
        if worst_lo is None or lo < worst_lo[0]:
            worst_lo = (lo, l)
        if worst_hi is None or hi < worst_hi[0]:
            worst_hi = (hi, l)
    c6 = c6 and worst_lo[0] > Fraction(1, 10**6) and worst_hi[0] > Fraction(1, 10**6)
    print(f"C6 {c6}: p12/q12 = {p12}/{q12}, p13/q13 = {p13}/{q13}; min distance above an integer"
          f" {float(worst_lo[0]):.3e} at l = {worst_lo[1]}, below {float(worst_hi[0]):.3e} at l = {worst_hi[1]}")
    ok &= c6
    # C7 with rational bounds: ln 2 < 0.6932, ln Kmax = 10499 ln 10 < 10499 * 2.3026
    lhs = 2 * Fraction(6932, 10000) + Fraction(L) * (2 + 10499 * Fraction(23026, 10000)) / 3
    c7 = lhs < K0 * ln2_lo / 10**6
    print("C7", c7, "left side <", float(lhs))
    ok &= c7
    for K in (K0, Kmax):
        T = 46211 * d * K // 10**5 + 1
        hnum = T * Nn + 3**n * (Nn * (n + 1) + 2 * L + n) < 3**n * K
        print("hnum at K = 10^%d:" % (len(str(K)) - 1), hnum)
        ok &= hnum
    print("ALL", ok)


if __name__ == "__main__":
    main()
