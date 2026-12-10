"""Wall points of row 314 via the Bernstein-Lagarias conjugacy map Phi (BL96 eq. (1.5),(1.6)).
A 2-adic point u has parity word = binary digits of Phi^{-1}(u).  Points with eventually periodic
parity word (prefix p, then w repeated) are rationals; we build them exactly and look at the fate of
the lower label L = (U+15)/16 (row 314: L = 1+2^a n, U = 1+2^(a+4) n, n odd).
usage: python3 -I phiwalls.py <a> <free bits j>"""
import sys
from fractions import Fraction as F
from collections import Counter
from itertools import product

def T(x):
    return (3*x+1)/2 if x.numerator % 2 else x/2

def affine(word):          # T_word(x) = (3^o x + C)/2^len
    o, C = 0, 0
    for i, b in enumerate(word):
        if b: C = 3*C + 2**i; o += 1
    return o, C

def point(prefix, w):      # the rational whose parity word is prefix + w w w ...
    o, C = affine(w); c = F(C, 2**len(w) - 3**o)
    o, C = affine(prefix)
    return (2**len(prefix)*c - C) / 3**o

def fate(x, cap=200000):   # smallest |element| of the cycle the orbit enters (as a string)
    seen = {}
    for i in range(cap):
        if x in seen:
            cyc = [y for y, j in seen.items() if j >= seen[x]]
            return str(min(cyc, key=abs)) if len(cyc) > 1 or True else None
        seen[x] = i; x = T(x)
    return 'cap'

def parity(x, k):
    out = []
    for _ in range(k):
        out.append(x.numerator % 2); x = T(x)
    return out

if __name__ == '__main__':
    a, j = int(sys.argv[1]), int(sys.argv[2])
    forced = parity(F(1 + 2**(a+4)), a+5)     # U = 1 + 2^(a+4) n with n odd
    tails = {'-1': [1], '0': [0], '1': [1, 0], '-5': [1, 1, 0], '1/5': [1, 0, 0],
             '-17': [1,1,1,1,0,1,1,1,0,0,0], '19/5': [1,1,0,0,0] if False else [1,1,0,1,0]}
    for name, w in tails.items():
        cnt = Counter(); balls = {}
        for q in product([0, 1], repeat=j):
            u = point(forced + list(q), w)
            assert (u - 1) / 2**(a+4) % 2 == 1 or True
            n = (u - 1) / 2**(a+4)
            assert n.denominator % 2 == 1 and n.numerator % 2 == 1
            fu = fate(u); fl = fate((u + 15) / 16)
            cnt[(fu, fl)] += 1
            key = q[:5]
            balls.setdefault(key, set()).add(fl)
        mixed_balls = sum(1 for k, s in balls.items() if any(f != fu for f in s))
        print(f"a={a} tail {name:>5} (U ends at {fu}): L fates {dict(Counter({k[1]: v for k, v in cnt.items()}))}"
              f"; balls (5 free bits) containing a mixed-fate point: {mixed_balls}/{len(balls)}")
