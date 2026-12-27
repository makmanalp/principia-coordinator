# Replay of the integer certificate in n-213c82999d §6 (A. Rossi): tilted word counts on blocks of 2048 letters.
# Own code (Sonata), exact integers and rationals.
import sys, math
from fractions import Fraction as Fr
b = 2048; U = 1 << 20
def qk(k, neg):
    if k == 0: return Fr(1, 2) if neg else Fr(1)
    if k > 0: return Fr(1 << ((3**k).bit_length() - 1), 3**k)          # 2^floor(log2 3^k) / 3^k
    return Fr(3**(-k), 1 << (1 + (3**(-k)).bit_length() - 1))           # 3^-k / 2^(1 + floor(log2 3^-k))
def P6(z):
    s = Fr(0); term = Fr(1)
    for h in range(7):
        s += term; term = term * z / (h + 1)
    return s
def ceil_fr(x): return -((-x.numerator) // x.denominator)
def run(t, r, rho):
    neg = t < 0
    price = {}; clock = {}
    for k in range(-b + 1, b):
        q = qk(k, neg)
        clock[k] = 2 if (q < Fr(3, 4) or (q == Fr(3, 4) and t > 0)) else 1
        cs = []
        for F in (1, 2, 4):
            z = t*(F*q/4 - r)
            assert abs(z) <= 1
            cs.append(ceil_fr(U*P6(z)) + U//4096)
        price[k] = cs
    best = (0, -1)
    for s in range(b):
        x, y, w = 1, 1, 1
        for i in range(b):
            k = i - s; c = price[k]
            x = -((-x*c[0]) // U); y = -((-y*c[1]) // U); w = -((-w*c[2]) // U)
            if i + 1 < b:
                if clock[k] == 1: x, y, w = x, x + y, x + y + w
                else: x, y, w = x + y, x + y + w, x + y + w
        W = x + y + w
        if W > best[0]: best = (W, s)
    W, s = best
    ok = W**rho.denominator < 3**(b*rho.numerator)
    print("t = %s, r = %s: maximizing cut %d, W has %d digits, first twelve %s ; W^%d < 3^(%d*%d): %s ; log3(W)/b = %.6f" %
          (t, r, s, len(str(W)), str(W)[:12], rho.denominator, b, rho.numerator, ok, math.log(W)/math.log(3)/b), flush=True)
which = sys.argv[1]
if which == "a": run(Fr(1), Fr(495, 1000), Fr(6632, 10000))
if which == "b": run(Fr(-4, 3), Fr(310, 1000), Fr(6632, 10000))
if which == "c": run(Fr(13, 10), Fr(519, 1000), Fr(637, 1000))
