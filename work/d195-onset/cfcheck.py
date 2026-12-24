"""Independent certificate for the continued fraction of log_2 3 and the K*Lambda floor it gives.

Stdlib, exact integers.  Written from the statement, not from d190's cf.py: it uses a different
pair of series, ln(3/2) = 2 atanh(1/5) and ln(4/3) = 2 atanh(1/7), so that
    log_2 3 = (2A + B) / (A + B),  A = atanh(1/5), B = atanh(1/7),
and it checks the *cylinder* condition directly: the given partial quotients a_0..a_N are the
true ones iff log_2 3 lies strictly between p_N/q_N and (p_N + p_(N-1))/(q_N + q_(N-1)).

Usage: python3 -I cfcheck.py CF_FILE [BITS]
Prints: the certified prefix length, the largest partial quotients, and for the ranges
[10^10, 10^2000], [10^2000, 10^10499] the largest (a_(n+1) + 2) over odd n with q_n in range.
"""
from __future__ import annotations

import sys

sys.set_int_max_str_digits(0)


def atanh_inv(k: int, bits: int) -> tuple[int, int]:
    """(lo, hi) with lo <= 2^bits * atanh(1/k) <= hi; every term floored once, exact numerators."""
    one = 1 << bits
    k2 = k * k
    total = 0
    n = 0
    p = k  # k^(2n+1)
    while True:
        d = (2 * n + 1) * p
        t = one // d
        if t == 0:
            break
        total += t
        n += 1
        p *= k2
    # n terms each floored (error < 1 each); tail sum_{m>=n} 1/((2m+1)k^(2m+1)) * 2^bits < 2 * (first omitted) < 2
    return total, total + n + 2


def convergents(a: list[int]) -> tuple[list[int], list[int]]:
    p = [a[0], a[0] * a[1] + 1]
    q = [1, a[1]]
    for i in range(2, len(a)):
        p.append(a[i] * p[-1] + p[-2])
        q.append(a[i] * q[-1] + q[-2])
    return p, q


def main() -> None:
    a = [int(t) for t in open(sys.argv[1]).read().split()]
    bits = int(sys.argv[2]) if len(sys.argv) > 2 else 70400
    alo, ahi = atanh_inv(5, bits)
    blo, bhi = atanh_inv(7, bits)
    # beta = (2A+B)/(A+B) = 1 + A/(A+B), increasing in A, decreasing in B
    lo_num, lo_den = 2 * alo + bhi, alo + bhi
    hi_num, hi_den = 2 * ahi + blo, ahi + blo
    p, q = convergents(a)
    # largest N such that [lo, hi] sits strictly inside the cylinder of a_0..a_N
    best = -1
    for nn in range(len(a) - 1, 0, -1):
        x_num, x_den = p[nn], q[nn]
        y_num, y_den = p[nn] + p[nn - 1], q[nn] + q[nn - 1]
        if nn % 2 == 0:  # p_n/q_n < beta < mediant
            ok = x_num * lo_den < lo_num * x_den and hi_num * y_den < y_num * hi_den
        else:  # mediant < beta < p_n/q_n
            ok = y_num * lo_den < lo_num * y_den and hi_num * x_den < x_num * hi_den
        if ok:
            best = nn
            break
    print("terms in file", len(a), "certified a_0..a_N with N =", best, "bits", bits)
    print("log10 q_N ~", len(str(q[best])) - 1)
    N = best
    big = sorted(((a[i], i) for i in range(1, N + 1)), reverse=True)[:12]
    print("largest partial quotients (a_i, i):", big)
    print("sum of a_1..a_N (Stern-Brocot steps):", sum(a[1 : N + 1]))
    for lo_e, hi_e in ((10, 2000), (2000, 10499), (10, 10499), (0, 10499)):
        lo, hi = 10**lo_e, 10**hi_e
        m = max(((a[n + 1] + 2, n) for n in range(1, N, 2) if lo <= q[n] <= hi), default=None)
        m_all = max(((a[n + 1] + 2, n) for n in range(1, N, 2) if q[n] <= hi), default=None)
        last = max(n for n in range(1, N, 2) if q[n] <= hi)
        print(f"range 10^{lo_e}..10^{hi_e}: max(a_(n+1)+2) over odd n in range = {m};"
              f" over all odd n with q_n <= top = {m_all}; last odd n = {last}, needs N >= {last + 1}")


if __name__ == "__main__":
    main()
