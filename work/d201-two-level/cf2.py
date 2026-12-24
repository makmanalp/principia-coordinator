"""Second certificate for the partial quotients of log_2 3 (stdlib, exact integers).

Independent of work/d190-convergent/cf.py: other series, and a cylinder test instead of two
parallel expansions.  ln(3/2) = 2 atanh(1/5), ln(4/3) = 2 atanh(1/7), so with A = atanh(1/5),
B = atanh(1/7):  log_2 3 = (2A + B) / (A + B).

Usage: python3 -I cf2.py BITS LIST.txt
  LIST.txt holds candidate partial quotients a_0 a_1 ... (any source).  The script finds the
  largest N such that the real number log_2 3 provably lies strictly inside the cylinder of
  a_0..a_N (between p_N/q_N and (p_N+p_(N-1))/(q_N+q_(N-1))), and prints N and the size of q_N.
  Every a_n with n <= N is then a true partial quotient.
"""

from __future__ import annotations

import sys

sys.set_int_max_str_digits(0)


def atanh_inv(k: int, bits: int) -> tuple[int, int]:
    """(lo, hi) with lo <= 2^bits * atanh(1/k) < hi.

    Iterated floor division is exact: power = floor(2^bits / k^(2n+1)).  Each summand
    floor(power/(2n+1)) is below the true term by less than 2 (two floors).  The tail after the
    last nonzero power is below k^2/(k^2-1) < 2.
    """
    power = (1 << bits) // k
    k2 = k * k
    total = 0
    n = 0
    while power:
        total += power // (2 * n + 1)
        power //= k2
        n += 1
    return total, total + 2 * n + 2


def inside(
    pn: int, qn: int, pm: int, qm: int, lo: tuple[int, int], hi: tuple[int, int]
) -> bool:
    """Is [lo, hi] strictly inside the open interval between pn/qn and (pn+pm)/(qn+qm)?"""
    e1 = (pn, qn)
    e2 = (pn + pm, qn + qm)
    left, right = (e1, e2) if e1[0] * e2[1] < e2[0] * e1[1] else (e2, e1)
    return left[0] * lo[1] < lo[0] * left[1] and hi[0] * right[1] < right[0] * hi[1]


def main() -> None:
    bits = int(sys.argv[1])
    quotients = [int(t) for t in open(sys.argv[2]).read().split()]
    a_lo, a_hi = atanh_inv(5, bits)
    b_lo, b_hi = atanh_inv(7, bits)
    lo = (2 * a_lo + b_lo, a_hi + b_hi)  # lower bound of log_2 3 as a fraction
    hi = (2 * a_hi + b_hi, a_lo + b_lo)
    # convergents
    ps = [quotients[0]]
    qs = [1]
    p0, q0, p1, q1 = 1, 0, quotients[0], 1
    for a in quotients[1:]:
        p0, q0, p1, q1 = p1, q1, a * p1 + p0, a * q1 + q0
        ps.append(p1)
        qs.append(q1)
    # largest N with the cylinder test true (the test is monotone: cylinders are nested)
    good, bad = 0, len(quotients)
    if not inside(ps[0], qs[0], 1, 0, lo, hi):
        raise SystemExit("a_0 fails")
    while bad - good > 1:
        mid = (good + bad) // 2
        if inside(ps[mid], qs[mid], ps[mid - 1], qs[mid - 1], lo, hi):
            good = mid
        else:
            bad = mid
    print(
        f"bits {bits}: candidates {len(quotients)}, certified a_0..a_{good};"
        f" q_{good} has {len(str(qs[good]))} digits"
    )


if __name__ == "__main__":
    main()
