"""Margin of the four-rank block count as a function of alpha, with certified enclosures.

coefficient(alpha) = alpha * (f_5 log_3 Z_5(1/alpha) + f_7 log_3 Z_7(1/alpha)),  Z_l(t) = sum_s N_s s^(1+t),
f_5 = 7a - 11, f_7 = 8 - 5a, a = log_2 3; margin = 1 - coefficient.  Histograms N_s: fibers.json
(written by fibers.py).  Part 1: interval arithmetic (iv.py).  Part 2: an all-integer certificate
at alpha = 3/10 in the style of n-141b239d75 section 4.
`python3 -I margin.py`
"""
from __future__ import annotations

import json
import os
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from iv import A, Iv, log3  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
HIST = {int(k): v["hist"] for k, v in json.load(open(os.path.join(HERE, "fibers.json"))).items()}
assert HIST[5] == [13387, 9655, 7863, 4723, 2024, 930, 262, 79, 29, 1]
assert sum(HIST[7]) == 2649868 and sum((s + 1) * n for s, n in enumerate(HIST[7])) == 7395585

_cache: dict = {}


def log3Z(l: int, t: Fraction) -> Iv:
    """Enclosure of log_3 sum_s N_s s^(1+t)."""
    key = (l, t)
    if key not in _cache:
        tot = Iv(0)
        for s, n in enumerate(HIST[l], start=1):
            tot = tot + Iv(n) * (Iv(s).pow(Iv(1 + t)) if s > 1 else Iv(1))
        _cache[key] = log3(tot)
    return _cache[key]


def coefficient(alpha: Fraction) -> Iv:
    t = 1 / alpha
    f5, f7 = 7 * A - 11, 8 - 5 * A
    return Iv(alpha) * (f5 * log3Z(5, t) + f7 * log3Z(7, t))


def iroot_ceil(n: int, k: int) -> int:
    lo, hi = 0, 1
    while hi**k < n:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid**k >= n:
            hi = mid
        else:
            lo = mid + 1
    return lo


def integer_certificate() -> None:
    """alpha = 3/10, t = 10/3: s^(1+t) = s^(13/3) <= ceil((10^18 s^13)^(1/3)) / 10^6."""
    cs = {}
    for l in (5, 7):
        R = sum(n * iroot_ceil(10**18 * s**13, 3) for s, n in enumerate(HIST[l], start=1))
        # 0.3 log_3 Z < c/1000  <=  (R/10^6)^300 < 3^c  <=  R^300 < 10^1800 3^c
        c = 1
        while not R**300 < 10**1800 * 3**c:
            c += 1
        # c is in units of 1/1 here for 1000*0.3*log_3 Z?  no: (R/10^6)^300 < 3^c means 300 log_3 Z < c
        cs[l] = (R, c)
    (R5, c5), (R7, c7) = cs[5], cs[7]
    print("integer certificate at alpha = 3/10:")
    print("  R_5 =", R5, " least c_5 with R_5^300 < 10^1800 3^c_5:", c5, " so 0.3 log_3 Z_5 <", Fraction(c5, 1000))
    print("  R_7 =", R7, " least c_7 with R_7^300 < 10^1800 3^c_7:", c7, " so 0.3 log_3 Z_7 <", Fraction(c7, 1000))
    # coefficient < (c5 (7a-11) + c7 (8-5a))/1000 = (a (7 c5 - 5 c7) + 8 c7 - 11 c5)/1000
    slope = 7 * c5 - 5 * c7
    assert 2**1054 < 3**665 and 3**306 < 2**485          # 1054/665 < a < 485/306
    a_bound = Fraction(485, 306) if slope > 0 else Fraction(1054, 665)
    bound = (a_bound * slope + 8 * c7 - 11 * c5) / 1000
    print("  7 c_5 - 5 c_7 =", slope, "; with", "a < 485/306" if slope > 0 else "a > 1054/665", "coefficient <", bound, "=", float(bound))
    assert bound < 1


def main() -> None:
    print("alpha   log3 Z_5      log3 Z_7      coefficient (enclosure)          margin >=      decades per trit")
    for al in ("1/11", "1/5", "1/4", "3/10", "1/3", "7/20", "9/25", "37/100", "373/1000", "187/500", "3/8"):
        alpha = Fraction(al)
        c = coefficient(alpha)
        mg = 1 - c
        per = float((Iv(3).ln() / Iv(10).ln() / mg).hi) if mg.lo > 0 else float("nan")
        print(f"{al:8s}{float(log3Z(5, 1 / alpha).hi):12.6f}  {float(log3Z(7, 1 / alpha).hi):12.6f}  "
              f"[{float(c.lo):.9f}, {float(c.hi):.9f}]   {float(mg.lo):.9f}   {per:8.2f}")
    integer_certificate()


if __name__ == "__main__":
    main()
