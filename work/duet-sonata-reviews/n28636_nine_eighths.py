# Own checks (Sonata) for part m-28636e2bda0d.
# (a) The constant of the nearest-integer bound in the form I remember for Dubickas 2006:
#     limsup ||xi (p/q)^n|| >= E(q/p)/p, E(z) = (1 - (1 - z) T(z))/(2z), T(z) = prod_{m>=0} (1 - z^(2^m)).
#     Check: it must give 0.238117... at 3/2 (the well-known value) and Hart's 0.0624692536 at 9/8.
# (b) The orbit <-> xi dictionary for g(z) = ceil(9z/8) on the class {0, 7} mod 8, checked exactly on finite runs:
#     if z, g z, ..., g^(n-1) z are all in the class and xi = (g^n z + t) (8/9)^n / 8 with 0 <= t < 1, then
#     ||xi (9/8)^k|| <= 1/9 for k < n, with the fractional part in [0, 1/9] when g^k z = 0 mod 8 and in [8/9, 1) when = 7 mod 8.
#     Conversely from the nearest integers n_k and signs of the remainders one recovers z_k = 8 n_k or 8 n_k - 1.
from fractions import Fraction as Fr
from decimal import Decimal, getcontext
import math
getcontext().prec = 50
for p, q in ((3, 2), (9, 8)):
    z = Decimal(q)/Decimal(p); T = Decimal(1); zz = z
    for _ in range(80): T *= (1 - zz); zz = zz*zz
    print("(a) p/q = %d/%d: E(q/p)/p = %s ; 1/(2q) = %s ; 1/p = %s" % (p, q, str((1 - (1 - z)*T)/(2*z)/p)[:16], str(Decimal(1)/(2*q))[:10], str(Decimal(1)/p)[:10]))
def g(z): return -((-9*z)//8)
runs = 0; steps = 0; ok = True; longest = (0, 0); edge = 0
for z0 in list(range(1, 200001)) + [-2 - k for k in range(1, 2001)]:
    zs = [z0]
    while zs[-1] % 8 in (0, 7) and len(zs) < 200: zs.append(g(zs[-1]))
    n = len(zs) - 1
    if n == 0: continue
    runs += 1; longest = max(longest, (n, z0))
    for t in (Fr(0), Fr(1, 2), Fr(99, 100)):      # t = 1 is the closed endpoint: there the value can be an integer
        xi = (zs[n] + t) * Fr(8, 9)**n / 8
        for k in range(n):
            u = xi * Fr(9, 8)**k; fl = u.numerator // u.denominator; fr = u - fl; steps += 1
            if zs[k] % 8 == 0:
                if not (0 <= fr <= Fr(1, 9) and 8*fl == zs[k]): ok = False
            else:
                if not (Fr(8, 9) <= fr < 1 and 8*(fl + 1) - 1 == zs[k]): ok = False
# the endpoint t = 1: count how often the value xi (9/8)^k is then exactly an integer (distance 0, still <= 1/9)
for z0 in range(1, 20001):
    zs = [z0]
    while zs[-1] % 8 in (0, 7) and len(zs) < 200: zs.append(g(zs[-1]))
    n = len(zs) - 1
    for k in range(n):
        u = (zs[n] + 1) * Fr(8, 9)**n / 8 * Fr(9, 8)**k
        d = abs(u - round(u))
        if d > Fr(1, 9): ok = False
        edge += (d == 0)
print("(b) %d starts with a confined run (z from 1 to 200000 and from -3 to -2002), %d (start, t, k) checks: dictionary holds: %s ; longest run in this range: %d steps at z = %d" % (runs, steps, ok, longest[0], longest[1]))
print("    at the endpoint t = 1 (z up to 20000): distance to the nearest integer never exceeds 1/9; it is exactly 0 in %d cases" % edge)
