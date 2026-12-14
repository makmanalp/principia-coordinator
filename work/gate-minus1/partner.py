#!/usr/bin/env python3 -I
"""Dingus49: thread-local single helpers of the power-window thread (u = 3^34 v + A1 -> 0), exact integers.

A helper c(v) = (2^a u - c_p)/3^o is fixed by a parity word p (odd steps at positions k_1<...<k_o, length
n = k_o+1, T^n(x) = (3^o x + c_p)/2^n) and an exponent a.  Its 2-adic value at the thread point u = 0 is
beta = -c_p/3^o, with T^n(beta) = 0.  If the orbit of 9 beta - 1 (in Z[1/3]) reaches -1 after e' even and
o' odd steps, then for every integer v with d = v2(u) >= d1, u = 2^d w:
    T^(a+d)(c) = w,   T^(a+d)(9c-1) = 3^(d+r) w - 1,   r = a - o - e' + 2,
i.e. Q(c) is the ladder statement E_(d+r)(w): P(w) <-> P(3^(d+r) w - 1), while Q(B) is E_(d-2)(w).
r = -2: "K partner" (whole sibling); r = -1: "K+1 partner" (the open half); r = -3: "K-1" (Dingus48's f*).

Enumerates words with o odd steps, optional profile prefix (beta = 50 mod 256, i.e. c = 2098 mod 2304),
solves 2^a A1 = c_p + 3^o mod 3^(o+2) (integrality for every v and c = 1 mod 9) for a in a window, applies
the Shield-type size premise 0 < c(0) < 2^30 A and slope <= 2^30 S, and reports r and the lower fate.
usage: partner.py O [--free] [--win LO HI] [--nmax N]"""
import sys, itertools
from fractions import Fraction as Fr
A = 126768278387294290; S = 2 ** 32 * 3 ** 16; A1 = 11434924882485926; M = 3 ** 34
PRE = (1, 3, 4, 7)          # odd positions among the first 8 steps of 50 mod 256

def lower_fate(cp, o, cap=4000):
    """orbit of 9*beta-1 = -(9 c_p + 3^o)/3^o: returns (cycle tag, n', o')"""
    y = Fr(-(9 * cp + 3 ** o), 3 ** o)
    n1 = o1 = 0
    seen = {}
    while n1 < cap:
        if y == -1: return ("-1", n1, o1)
        if y == 0: return ("0", n1, o1)
        if y.denominator == 1:
            if y in (-5, -7, -10): return ("-5", n1, o1)
            if y in (-17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34): return ("-17", n1, o1)
            if y in (1, 2): return ("1", n1, o1)
        if y.numerator % 2 == 0: y = y / 2
        else: y = (3 * y + 1) / 2; o1 += 1
        n1 += 1
    return ("?", n1, o1)

def main():
    o = int(sys.argv[1]); free = "--free" in sys.argv
    lo, hi = -6, 10
    if "--win" in sys.argv:
        i = sys.argv.index("--win"); lo, hi = int(sys.argv[i + 1]), int(sys.argv[i + 2])
    mod = 3 ** (o + 2)
    amax = 0
    while 2 ** (amax + 1) * 3 ** (34 - o) <= (S << 30): amax += 1     # slope premise
    nmax = amax - lo + 1
    if "--nmax" in sys.argv: nmax = min(nmax, int(sys.argv[sys.argv.index("--nmax") + 1]))
    table = {}
    for a in range(0, amax + 1): table[pow(2, a, mod) * A1 % mod] = a
    pre = () if free else PRE
    start = 0 if free else 8
    words = hits = 0; out = []
    for n in range(max(start + 1, len(pre) + 1), nmax + 1):
        mid = o - len(pre) - 1
        if mid < 0 or n - 1 < start: continue
        for ks in itertools.combinations(range(start, n - 1), mid):
            pos = pre + ks + (n - 1,)
            cp = 0
            for i, k in enumerate(pos): cp += 3 ** (o - 1 - i) << k
            words += 1
            a = table.get((cp + 3 ** o) % mod)
            if a is None or not (lo <= a - (n - 1) <= hi): continue
            c0 = ((A1 << a) - cp)
            assert c0 % 3 ** o == 0
            c0 //= 3 ** o
            if not (0 < c0 < (A << 30)): continue
            tag, n1, o1 = lower_fate(cp, o)
            e1 = n1 - o1
            r = a - o - e1 + 2 if tag == "-1" else None
            hits += 1
            res = c0 % 2304
            out.append((o, n, a, tag, r, n1, o1, res, c0, 2 ** a * 3 ** (34 - o), ",".join(map(str, pos))))
    print("# o=%d free=%s window a-(n-1) in [%d,%d] amax=%d nmax=%d words=%d priced helpers on 0=%d" % (o, free, lo, hi, amax, nmax, words, hits))
    print("# o n a lower r n' o' c0mod2304 c0 slope oddpos")
    for t in sorted(out, key=lambda t: (t[4] is None, -(t[4] or 0))):
        print(*t)
if __name__ == "__main__":
    main()
