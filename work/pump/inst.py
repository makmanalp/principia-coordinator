#!/usr/bin/env python3
"""Certificate numerals for three H1 pump instances, with replay on m = 0..60.  python3 -I inst.py"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import T, run, cell, centre, cycle_point, H1_FORCED, H1_START
from fractions import Fraction
rnd = random.Random(5)
def tup(s): return tuple(map(int, s))
INST = [('A relay, contracting loop', '00', '10', '01001000'), ('B relay, expanding loop', '0011', '101', '001000'), ('C merge, expanding loop', '00111001', '1', '00')]
for name, p, w, e in INST:
    p, w, e = tup(p), tup(w), tup(e)
    P = H1_FORCED + p; S = run(H1_START, P); S2 = run(S, w); F = run(S, e)
    assert S2 == S
    q, s, t = len(P), len(w), len(e)
    pi = cell(P)[0]; r = cell(w)[0]; er = cell(e)[0]
    ow, oe, op = sum(w), sum(e), sum(P)
    print('%s: prefix %s (q=%d, B = %d mod 2^%d) -> state %s; loop %s (s=%d, lap class x = %d mod 2^%d, %d odd) -> %s; exit %s (t=%d, x = %d mod 2^%d, %d odd) -> %s'
          % (name, ''.join(map(str, P)), q, pi, q, S, ''.join(map(str, w)), s, r, s, ow, S2, ''.join(map(str, e)), t, er, t, oe, F))
    print('   centre B* = %s, cycle point x* = %s, clock n_m = %d + %d m, odd steps %d + %d m, c/B -> 3^(%d+%dm)/2^(%d+%dm)' % (centre(P, w), cycle_point(w), q + t, s, op + oe, ow, op + oe, ow, q + t, s))
    if F != (0, 0):
        xc = cycle_point(w); r2, a2, o2 = cell(w + e); xe = a2 + Fraction(3 ** o2, 1 << len(w + e)) * (xc - r2)
        print('   exit image of the cycle point E(x*) = %s = %d mod 9; gate uniform for m >= %d' % (xe, xe.numerator * pow(xe.denominator, -1, 9) % 9, max(0, -(-(2 - oe) // ow))))
    cls = []
    for m in range(0, 61):
        word = P + w * m + e; n = len(word); rr, a, o = cell(word)
        if m < 3: cls.append('m=%d: B = %d mod 2^%d' % (m, rr, n))
        for _ in range(3):
            tt = rnd.randrange(1 << 60, 1 << 61)
            while (rr + (tt << n)) % 9 != 1: tt += 1
            B = rr + (tt << n); x, y = B, 9 * B - 1; early = False
            for i in range(n):
                early |= x == y; x, y = T(x), T(y)
            if F == (0, 0): assert x == y and not early
            elif F == (2, -1): assert y == 9 * x - 1 and (x % 9 == 1 or m < max(0, -(-(2 - oe) // ow))), (m, x % 9)
    print('   ' + '; '.join(cls)); print('   replay m = 0..60, three random ~%d-bit callers each: ok' % 80)
