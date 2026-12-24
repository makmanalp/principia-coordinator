"""Band extension from a certified table of partial quotients of log_2 3 (stdlib, exact integers).

Usage: python3 -I band.py QUOTIENTS.txt TOP_DIGITS      (e.g. cf_log2_3_195517.txt 100000)

Checks, for top = 10^TOP_DIGITS, the hypotheses of Theorem 2 of n-f852573eba (K >= 10^30,
d^11 <= K, d K Lambda >= 1, L least with 8(2 d K^2 + 3) < 3^L, spacing for l <= L) uniformly
for 10^2000 <= K <= top.  Lemma 1 there: for Lambda > 0 either K Lambda >= ln2 / 2 or S/K is a
convergent p_n/q_n with n odd, q_n <= K, and K Lambda > ln 2 / (a_(n+1) + 2).
Nothing here is Lean-checked.
"""

from __future__ import annotations

import sys
from fractions import Fraction

sys.set_int_max_str_digits(0)
LN2_LO = Fraction(6931, 10000)  # ln 2 > 0.6931
LN3_OVER_LN2_HI = Fraction(15850, 10000)  # log_2 3 < 1.585


def ilog3(x: int) -> int:
    """floor(log_3 x) for x >= 1."""
    n = int(x.bit_length() / 1.5849625007211562)
    while 3 ** (n + 1) <= x:
        n += 1
    while 3**n > x:
        n -= 1
    return n


def main() -> None:
    a = [int(t) for t in open(sys.argv[1]).read().split()]
    top_digits = int(sys.argv[2])
    top = 10**top_digits
    last = len(a) - 1
    q = [1]
    q0, q1 = 0, 1
    for x in a[1:]:
        q0, q1 = q1, x * q1 + q0
        q.append(q1)
    amax = max(a[1:])
    print(
        f"certified a_0..a_{last}; q_{last} has {len(str(q[last]))} digits;"
        f" largest quotient {amax} at index {a.index(amax)} ({'odd' if a.index(amax) % 2 else 'even'})"
    )
    # odd n with q_n <= top; each needs a_(n+1) certified
    odd = [n for n in range(1, last, 2) if q[n] <= top]
    n_top = odd[-1]
    assert q[n_top + 2] > top and n_top + 2 < last, "table too short for this top"
    best = max(odd, key=lambda n: a[n + 1])
    m_star = a[best + 1] + 2
    print(
        f"odd n with q_n <= 10^{top_digits}: n <= {n_top}; max(a_(n+1)+2) = {m_star} at n = {best}"
        f" (q_n has {len(str(q[best]))} digits)"
    )
    runner = sorted((a[n + 1] for n in odd), reverse=True)[:5]
    print(f"five largest a_(n+1) on that side: {runner}")
    # d with d * ln2 >= m_star, so d K Lambda >= 1 for every shape with Lambda > 0 and K <= top
    d = int(Fraction(m_star) / LN2_LO) + 1
    assert d * LN2_LO >= m_star
    print(f"C1: d = {d}, d * 0.6931 = {float(d * LN2_LO):.1f} >= {m_star}")
    assert d**11 <= 10**2000
    print(f"d^11 has {len(str(d**11))} digits <= 10^2000 (and K >= 10^2000 >= 10^30)")
    # L at K = top (L is nondecreasing in K)
    big_l, pw = 0, 1
    bound = 8 * (2 * d * top * top + 3)
    while pw <= bound:
        pw *= 3
        big_l += 1
    # spacing: q_m <= L < q_(m+1) gives ||l beta|| > 1/(q_m + q_(m+1)) for 1 <= l <= L
    m = max(i for i in range(last) if q[i] <= big_l)
    delta = Fraction(1, q[m] + q[m + 1])
    print(
        f"L(top) = {big_l}; q_{m} = {q[m]} <= L < q_{m + 1} = {q[m + 1]};"
        f" spacing delta = 1/{q[m] + q[m + 1]}"
    )
    # hsp_of_spacing: 2 ln2 + L (2 + ln K)/3 < K ln2 delta, for 10^2000 <= K <= top.
    # left side <= 2 + L (2 + ln top)/3 with ln top < 2.31 * top_digits; right side >= 10^2000 * 0.6931 * delta
    lhs = 2 + Fraction(big_l) * (2 + Fraction(231, 100) * top_digits) / 3
    rhs = 10**2000 * LN2_LO * delta
    assert lhs < rhs
    print(
        f"spacing side condition: left < {float(lhs):.3g} < right (> 10^{len(str(int(rhs))) - 1})"
    )
    # negative control: a smaller d fails C1 at the record convergent
    kk = q[best]
    zeta_lo = a[best + 1]  # zeta_(n+1) > a_(n+1)
    # K Lambda = ln2 * q_n / (zeta q_n + q_(n-1)) < ln2 / a_(n+1) < 0.6932 / a_(n+1)
    d_bad = int(Fraction(zeta_lo) / Fraction(6932, 10000)) - 1
    assert d_bad * Fraction(6932, 10000) < zeta_lo
    print(
        f"negative control: d = {d_bad} gives d K Lambda < 1 at K = q_{best} ({len(str(kk))} digits)"
    )
    # exact sample of hnum of TwoLevelNoCycleLam.no_two_level_cycle_lam with this d and the generic
    # row of Theorem 2 (n = floor(log_3 K), k = floor(0.415037 (n-1)), U = 2 d K^2 + 3, T = floor(0.46211 d K) + 1)
    for e in sorted({2000, 10499, top_digits}):
        for kk in (10**e, 3 * 10**e + 7 if e < top_digits else 10**e - 3):
            n = ilog3(kk)
            k = 415037 * (n - 1) // 10**6
            big_u = 2 * d * kk * kk + 3
            ell = ilog3(8 * big_u) + 1
            t = 46211 * d * kk // 10**5 + 1
            nn = 7**k * 3 ** (n - 2 * k)
            left = t * nn + 3**n * (nn * (n + 1) + 2 * ell + n)
            assert left < 3**n * kk and ell <= big_l
            ratio = len(str(3**n * kk)) - len(str(left))
            print(
                f"hnum at K ~ 10^{e}: n = {n}, k = {k}, L = {ell}: holds, by about {ratio} decades"
            )
    # bar past the table (Corollary C' of n-bc4f34192c with this top): a_(n+1) > ln2 K^(2/5) - 2
    print(
        f"past the table: a_(n+1) > ln2 * K^(2/5) - 2 > 10^{(2 * top_digits) // 5 - 1}"
    )


if __name__ == "__main__":
    main()
