"""Exact-integer check of a block certificate (stdlib).
For alpha = A/B and a block with fiber histogram N_s (N_s fibers hold s words):
  R = sum_s N_s * ceil( (10^(18A) s^(A+B))^(1/A) )   >=  10^18 * sum N_s s^(1+1/alpha),
  c = least integer with R^(1000A) < 10^(18000A) * 3^(cB)   =>  alpha*log_3 Z < c/1000.
The coefficient is sum_blocks (c/1000) * density, density = p*a + q, a = log_2 3,
bounded with 15849/10000 < a < 317/200 (checked: 2^15849 < 3^10000, 3^200 < 2^317).
usage: python3 -I cert.py   (reads hist.json written by the runs)
"""
from __future__ import annotations

import json
import sys
from fractions import Fraction


def iroot_ceil(x: int, k: int) -> int:
    lo, hi = 0, 1 << (x.bit_length() // k + 2)
    while lo < hi:  # least r with r^k >= x
        mid = (lo + hi) // 2
        if mid**k >= x:
            hi = mid
        else:
            lo = mid + 1
    return lo


def cmille(ns: list[int], A: int, B: int) -> int:
    R = sum(n * iroot_ceil(10 ** (18 * A) * s ** (A + B), A) for s, n in enumerate(ns, 1))
    lhs = R ** (1000 * A)
    base = 10 ** (18000 * A)
    lo, hi = 0, 40000
    while lo < hi:
        mid = (lo + hi) // 2
        if lhs < base * 3 ** (mid * B):
            hi = mid
        else:
            lo = mid + 1
    return lo


def coefficient(blocks: list[tuple[list[int], int, int]], A: int, B: int) -> tuple[Fraction, list[int]]:
    """blocks: (histogram, p, q) with density p*a+q.  Returns an upper bound."""
    assert 2**15849 < 3**10000 and 3**200 < 2**317
    cs = [cmille(ns, A, B) for ns, _, _ in blocks]
    slope = sum(Fraction(c, 1000) * p for c, (_, p, _) in zip(cs, blocks))
    const = sum(Fraction(c, 1000) * q for c, (_, _, q) in zip(cs, blocks))
    a = Fraction(317, 200) if slope > 0 else Fraction(15849, 10000)
    return slope * a + const, cs


def main() -> None:
    H = json.load(open(sys.argv[1] if len(sys.argv) > 1 else "hist.json"))
    for name, spec in H["certificates"].items():
        blocks = [(H["hist"][b], p, q) for b, p, q in spec["blocks"]]
        for A, B in spec["alphas"]:
            v, cs = coefficient(blocks, A, B)
            print(f"{name}: alpha={A}/{B}: c/1000 per block {cs}; coefficient <= {v} = {float(v):.6f} -> {'< 1 PASS' if v < 1 else '>= 1 no certificate'}")


if __name__ == "__main__":
    main()
