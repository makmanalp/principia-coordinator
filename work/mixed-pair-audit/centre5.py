#!/usr/bin/env python3
"""Second negative centre for the audit of n-d666ffd2cd: M5=(-5,1), binary coordinate on the cycle -5,-7,-10
(v_2(x+1) = 2,1,0 there, so a price in v_2(u+1) is bounded along the whole forward orbit).
U5_R = (-(5*2^R+1)/3, (2^R-1)/3), R even, 3 not dividing R.  Exact rationals, stdlib."""
from fractions import Fraction as Fr
def is_pow(q, base):
    if q <= 0: return None
    n = 0
    while q > 1: q /= base; n += 1
    while q < 1: q *= base; n -= 1
    return n if q == 1 else None
def member5(V):
    x = V[0]; D = V[1]-V[0]; assert x.denominator == 1; x = x.numerator; e = k = 0
    while x != -5:
        if x >= 0 or x in (-1, -17): return False
        if x % 2: x = (3*x+1)//2; k += 1
        else: x //= 2; e += 1
    return is_pow(D*Fr(3**k, 2**(e+k))/6, Fr(9, 8)) is not None
tests = fails = 0; vmax = 0
for R in range(2, 401, 2):
    if R % 3 == 0: continue
    P0 = (Fr(-(5*2**R+1), 3), Fr(2**R-1, 3)); P = P0
    assert P[0].denominator == 1 and P[1].numerator % 3
    for j in range(R):
        P = ((3*P[0]+1)/2, (3*P[1]+1)/2) if P[0].numerator % 2 else (P[0]/2, P[1]/2)
    assert P == (Fr(-5), Fr(1))
    for (p, a, b) in [(0, q+1, 1) for q in (1, 2, 3, 5, 10, 40, 200)] + [(4, 3, 7), (min(10, R-2), 9, 3**5), (min(20, R-2), 12, 1)]:
        if b*8 >= 5*(3**(a-1)-int(8**((a-1)/2))-1)*2**(R-p): continue
        r = (P0[0].numerator) % (2**p) if p else 0
        V = tuple(Fr(3**a)*(c-r)/2**p+b for c in P0)
        tests += 1; fails += (not member5(V))
print("centre (-5,1): U5_R reaches it in R steps for all even R<=400 with 3 not dividing R; %d bounded tests, %d opposite" % (tests, fails))
