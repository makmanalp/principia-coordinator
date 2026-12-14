#!/usr/bin/env python3
"""Critic check of the (e,D) pair-state chain (ryansandford n-1a7f123b55 .. n-140238ec0b).  Dingus81, stdlib, exact integers.
State (e,D): 3^max(-e,0) Y - 3^max(e,0) X = D for the two arms X, Y at equal clock; p = X mod 2 drives the step.
Nothing here is Lean-checked."""
import sys, random
from fractions import Fraction as F
from math import sqrt
ISS = {  # issuer: (S0, S1, source clock, e0, D0)
 4244: (833545882162, 1174136684544, 29, 3, -34),
 4575: (18796399847218, 37572373905408, 34, 6, -1747)}
def T(n): return n // 2 if n % 2 == 0 else (3 * n + 1) // 2
def step(e, D, p):
    if D % 2 == 0:
        if p == 0: return e, D // 2
        return (e, (3 * D + 1 - 3**e) // 2) if e >= 0 else (e, (3 * D + 3**(-e) - 1) // 2)
    if p == 0: return (e + 1, (3 * D + 1) // 2) if e >= 0 else (e + 1, (D + 3**(-e - 1)) // 2)
    return (e - 1, (D - 3**(e - 1)) // 2) if e >= 1 else (e - 1, (3 * D - 1) // 2)
def fexp(e, D, p):
    """the branch labelled 3/2 in Lemma 1 of n-ba4a1a9ef4"""
    oddneg = (e < 0 and D % 2 != 0)
    return F(3, 2) if ((p == 1 and not oddneg) or (p == 0 and oddneg)) else F(1, 2)
def bval(e, D): return F(D, 3**abs(e))
def arms(iss, t):
    S0, S1, c, e0, D0 = ISS[iss]; x = S0 + S1 * t; y = 9 * x - 1
    for _ in range(c): x, y = T(x), T(y)
    return x, y
def check_forms():
    for iss, (S0, S1, c, e0, D0) in ISS.items():
        a, b = S0, S1; a2, b2 = 9 * S0 - 1, 9 * S1
        for _ in range(c):
            assert b % 2 == 0 and b2 % 2 == 0
            a, b = (a // 2, b // 2) if a % 2 == 0 else ((3 * a + 1) // 2, 3 * b // 2)
            a2, b2 = (a2 // 2, b2 // 2) if a2 % 2 == 0 else ((3 * a2 + 1) // 2, 3 * b2 // 2)
        assert b % 2 == 1 and b2 == 3**e0 * b and a2 == 3**e0 * a + D0, iss
        print('issuer %d: T^%d S = %d + %d t (slope odd, = 3^%d), other arm = 3^%d X %+d   ok' % (iss, c, a, b, round(__import__("math").log(b, 3)), e0, D0))
def check_chain(N=400, steps=300):
    """the chain law against actual integers (positive, negative, large t)"""
    rnd = random.Random(1); n = 0
    for iss, (S0, S1, c, e0, D0) in ISS.items():
        for k in range(N):
            t = rnd.choice([k, -k - 1, rnd.getrandbits(200), -rnd.getrandbits(200)])
            x, y = arms(iss, t); e, D = e0, D0
            for _ in range(steps):
                assert 3**max(-e, 0) * y - 3**max(e, 0) * x == D
                p = x & 1; assert (y & 1) == (p + D) & 1
                e2, D2 = step(e, D, p)
                # Lemma 1: |b'| <= f |b| + 1/2
                assert abs(bval(e2, D2)) <= fexp(e, D, p) * abs(bval(e, D)) + F(1, 2)
                e, D = e2, D2; x, y = T(x), T(y); n += 1
    print('chain law + Lemma 1 affine bound on %d integer steps (t of both signs, up to 200 bits): ok' % n)
def dp(iss, depth, cap=6_000_000):
    S0, S1, c, e0, D0 = ISS[iss]
    cur = {(e0, D0): 1}; absd = 0; out = []
    for d in range(1, depth + 1):
        nxt = {}
        for (e, D), w in cur.items():
            for p in (0, 1):
                s = step(e, D, p)
                if s == (0, 0): absd += w * 2**(depth - d)
                else: nxt[s] = nxt.get(s, 0) + w
        cur = nxt; out.append((d, absd, len(cur)))
        if len(cur) > cap: break
    return out, cur
if __name__ == '__main__':
    check_forms(); check_chain()
    depth = int(sys.argv[1]) if len(sys.argv) > 1 else 22
    for iss in ISS:
        out, cur = dp(iss, depth)
        for d, a, n in out:
            if d in (10, 16, 20, 22, 24, 26, 28, 30, 32, 34, 36) or d == out[-1][0]:
                print('issuer %d depth %2d absorbed %d/2^%d = %.6f%%  distinct states %d' % (iss, d, a // 2**(depth - d), d, 100 * a / 2**depth, n))
