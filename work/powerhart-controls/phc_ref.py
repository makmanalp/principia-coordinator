#!/usr/bin/env python3
"""Stdlib reference for phc.c (Pandoro106, PowerHart world control).

World T(x) = x/2 (x even), (A x + D)/2 (x odd).  P(x): the orbit of x reaches
the cycle that the orbit of TGT reaches.  Rays x_s(n) = C + Q^s n, n = 1..N.
Prints, per s, up-fail and down-fail counts split into str/res exactly like phc.c
(res = x_s or x_{s+1} shares a prime with D).  Orbits capped at CAP steps or
|x| > 2^110 count as "DIV" (not P).
usage: phc_ref.py A D Q C TGT N SMAX [CAP]
"""
import sys
from math import gcd

def main():
    A, D, Q, C, TGT, N, SMAX = map(int, sys.argv[1:8])
    CAP = int(sys.argv[8]) if len(sys.argv) > 8 else 100000
    BIG = 1 << 110
    memo = {}

    def cycle_key(v):  # canonical name of the cycle through v: its min element
        m, w = v, v
        while True:
            w = w // 2 if w % 2 == 0 else (A * w + D) // 2
            if w == v:
                return m
            m = min(m, w)

    def fate(x):
        path, seen, v, steps = [], {}, x, 0
        while True:
            if v in memo:
                r = memo[v]
                break
            if v in seen:
                r = cycle_key(v)
                break
            seen[v] = 1
            path.append(v)
            steps += 1
            if steps > CAP or abs(v) > BIG:
                r = 'DIV'
                break
            v = v // 2 if v % 2 == 0 else (A * v + D) // 2
        for u in path:
            memo[u] = r
        return r

    t = fate(TGT)
    P = lambda x: fate(x) == t
    for s in range(SMAX + 1):
        up = [0, 0]; dn = [0, 0]
        for n in range(1, N + 1):
            x0, x1 = C + Q ** s * n, C + Q ** (s + 1) * n
            a, b = P(x0), P(x1)
            if a == b:
                continue
            r = int(gcd(x0, abs(D)) > 1 or gcd(x1, abs(D)) > 1)
            (up if a else dn)[r] += 1
        print(f"s={s} up str {up[0]} res {up[1]} down str {dn[0]} res {dn[1]}")

if __name__ == '__main__':
    main()
