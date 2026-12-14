#!/usr/bin/env python3
"""Step 3: synchronous mergers of the owner arms S(t), 9S(t)-1 on 2-adic cylinders of t (first disjunct of Paid: no price).
Dingus79, stdlib, exact integers.  Pair state: after i common steps n = T^i S, m = T^i(9S-1) satisfy 3^a m = 3^b n - g with
min(a,b) = 0 (start a=0,b=2,g=1; at clock 29 on the whole line: a=0,b=3,g=34, i.e. y = 27x - 34).  The parity of m is the
parity of n - g, so the state moves by the parity of n alone; merged = (0,0,0).
Usage: python3 -I merged.py DEPTH [leaffile]   -> R_d table (open cylinders t mod 2^d), merged leaves (r, d) with integer replay."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from b14lib import *
def step(st, p):
    a, b, g = st; q = (p + g) & 1
    if p == 0 and q == 0: g //= 2
    elif p == 0 and q == 1: b += 1; g = (3 * g - 3**a) // 2
    elif p == 1 and q == 1: g = (3 * g + 3**b - 3**a) // 2
    else: a += 1; g = (3 * g + 3**(b - 0)) // 2
    while a > 0 and b > 0: assert g % 3 == 0; a -= 1; b -= 1; g //= 3
    return (a, b, g)
if __name__ == '__main__':
    DEPTH = int(sys.argv[1])
    # check the state law on the whole-line prefix
    st = (0, 2, 1); n, m = S0, 9 * S0 - 1
    for i in range(29): st = step(st, n & 1); n, m = T(n), T(m); assert 3**st[0] * m == 3**st[1] * n - st[2]
    print('state at clock 29:', st)
    x0, x1 = fwd(S0, S1)[:2]
    # nodes: (r, x-const at depth d, state); x(t) = xc + 3^21 * (cylinder index); child bit decides the parity
    nodes = [(0, x0, x1, st)]; leaves = []
    print('d  open R_d  merged leaves so far  merged measure')
    from fractions import Fraction
    meas = Fraction(0)
    for d in range(DEPTH + 1):
        nxt = []
        for r, xc, sl, s in nodes:
            if s == (0, 0, 0): leaves.append((r, d)); meas += Fraction(1, 2**d); continue
            if d == DEPTH: nxt.append((r, xc, sl, s)); continue
            for bit in (0, 1):                           # t = r + 2^d bit + 2^(d+1) t'
                c = xc + sl * bit; p = c & 1
                nxt.append((r + (bit << d), c // 2, sl, step(s, 0)) if p == 0 else (r + (bit << d), (3 * c + 1) // 2, 3 * sl, step(s, 1)))
        print('%2d %9d %9d  %.6f' % (d, len(nxt), len(leaves), float(meas)))
        nodes = nxt
    for r, d in leaves[:2000] + leaves[-2000:]:
        for t in (r, r + 2**d, r + 5 * 2**d):
            assert Tk(S0 + S1 * t, 29 + d) == Tk(9 * (S0 + S1 * t) - 1, 29 + d), (r, d)
    print('integer replay of %d leaves (3 values of t each): ok' % min(len(leaves), 4000))
    print('merged measure = %s = %.8f; open cylinders at depth %d: %d' % (meas, float(meas), DEPTH, len(nodes)))
    if len(sys.argv) > 2:
        with open(sys.argv[2], 'w') as f:
            f.write('# merged leaves: t = r mod 2^d  =>  T^(29+d) S(t) = T^(29+d) (9 S(t) - 1)\n')
            for r, d in leaves: f.write('%d %d\n' % (r, d))
        with open(sys.argv[2] + '.open', 'w') as f:
            f.write('# open cylinders t = r mod 2^%d with pair state a b g (3^a m = 3^b n - g at clock %d)\n' % (DEPTH, 29 + DEPTH))
            for r, xc, sl, s in nodes: f.write('%d %d %d %d\n' % ((r,) + s))
