#!/usr/bin/env python3
"""Pandoro307: own copy of the relative-state merger chain (Hart App. A sec. 1; cf. work/p300-hart-side/merger_chain.py)
for T(x) = x/2 or (3x+s)/2. State Y = 3^m X + b, b integer, m >= 0; fair letter a = X mod 2; c = (a+b) mod 2.
Start pair (n, 3n+(3+s)/2): m=1, b=(3+s)/2. Balanced meeting: m=0, b=0. Also tracks b mod |s| (invariant: never 0
when |s|>1 and |s| does not divide (3+s)/2), and the first grade tie m=0.
Usage: chain.py s N L [seed]
"""

from __future__ import annotations

import math
import random
import sys


def main() -> None:
    s, N, L = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 307 + s
    rnd = random.Random(seed)
    P3 = [3**i for i in range(L + 3)]
    meet: list[int | None] = []
    tie: list[int | None] = []
    zero_mod_s = 0
    for _ in range(N):
        m, b = 1, (3 + s) // 2
        t_meet = t_tie = None
        for t in range(1, L + 1):
            a = rnd.getrandbits(1)
            c = (a + b) & 1
            mp = m + c - a
            if mp >= 0:
                b = ((3 * b if c else b) + s * c - (P3[mp] * s if a else 0)) // 2
                m = mp
            else:  # m = 0, c = 0, a = 1: swap roles, X' = 3Y' - (3b - s)/2
                b = -(3 * b - s) // 2
                m = 1
            if abs(s) > 1 and b % abs(s) == 0:
                zero_mod_s += 1
            if m == 0 and t_tie is None:
                t_tie = t
            if m == 0 and b == 0:
                t_meet = t
                break
        meet.append(t_meet)
        tie.append(t_tie)
    print(f"s={s} N={N} L={L} seed={seed} steps with b = 0 mod |s|: {zero_mod_s}")
    j = 2
    while 2**j <= L:
        ell = 2**j
        pm = sum(1 for x in meet if x is None or x > ell) / N
        pt = sum(1 for x in tie if x is None or x > ell) / N
        print(f"  l={ell:6d} P(no meet)={pm:.4f} sqrt(l)*={pm * math.sqrt(ell):.3f}  "
              f"P(no tie)={pt:.4f} sqrt(l)*={pt * math.sqrt(ell):.3f}")
        j += 1


if __name__ == "__main__":
    main()
