"""Continued fraction of log_2 3 with certified partial quotients (stdlib, exact integers).

ln 2 = 2 atanh(1/3), ln 3 = 2 atanh(1/2), fixed point with BITS bits and explicit error
bounds; the expansion is run on a lower and an upper rational bound and stops at the first
partial quotient where they disagree.  Usage: python3 -I cf.py [BITS] [OUT]
"""
from __future__ import annotations

import math
import sys


def atanh_inv(k: int, bits: int) -> tuple[int, int]:
    """Return (lo, hi) integers with lo <= 2^bits * atanh(1/k) <= hi."""
    one = 1 << bits
    term = one // k
    total = 0
    n = 0
    k2 = k * k
    while term:
        total += term // (2 * n + 1)
        term //= k2
        n += 1
    # each of the n terms was floored twice (error < 2 each); tail < 1
    return total, total + 2 * n + 2


def cf_certified(bits: int) -> list[int]:
    l2lo, l2hi = atanh_inv(3, bits)
    l3lo, l3hi = atanh_inv(2, bits)
    # x = ln3/ln2 in [l3lo/l2hi, l3hi/l2lo]
    a_num, a_den = l3lo, l2hi
    b_num, b_den = l3hi, l2lo
    out: list[int] = []
    while a_den and b_den:
        qa = a_num // a_den
        qb = b_num // b_den
        if qa != qb:
            break
        out.append(qa)
        a_num, a_den = a_den, a_num - qa * a_den
        b_num, b_den = b_den, b_num - qb * b_den
    return out[:-1]  # drop the last agreed term to be safe


def main() -> None:
    bits = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
    out = sys.argv[2] if len(sys.argv) > 2 else "cf_log2_3.txt"
    pq = cf_certified(bits)
    with open(out, "w") as f:
        f.write(" ".join(map(str, pq)) + "\n")
    print("bits", bits, "terms", len(pq), "first", pq[:22], "max", max(pq[1:]))


if __name__ == "__main__":
    main()
