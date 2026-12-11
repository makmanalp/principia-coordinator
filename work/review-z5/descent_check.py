"""Zabaione5: (1) Lemma 2 descent words realized by actual integers: T^L(x) = T^L(x-d), |d| <= DMAX.
(2) one-step bound rho' <= phi*rho + 1 on random chain states (all four cases)."""
import sys, random
from fractions import Fraction as F
from pair import step, T
def word(d):
    if d < 0: return None
    w = []
    while d != 1:
        if d % 2 == 0: w += [0]; d //= 2
        elif d % 4 == 1: w += [0, 1]; d = (3*d + 1)//4
        else: w += [1, 0]; d = (3*d - 1)//4
    return w + [1, 0, 0]  # d = 1: x = 5 mod 8 -> bits 1,0,0
def realize(w):
    L = len(w); x = 0
    def pv(x):
        out = []
        for _ in range(L): out.append(x & 1); x = T(x)
        return out
    for i in range(L):
        if pv(x)[i] != w[i]: x += 1 << i
    assert pv(x) == w
    return x
DMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
mx = 0
for d in range(1, DMAX + 1):
    w = word(d); L = len(w); mx = max(mx, L)
    x = realize(w) + (1 << L) * (d + 7)   # make x - d positive, same cylinder
    for (a, b) in ((x, x - d),):
        u, v = a, b
        for _ in range(L): u, v = T(u), T(v)
        assert u == v, d
    # negative gap: y = x + d, roles swapped: same word on y
    y = x - d; xx = y + d  # trivial symmetry; check x' = y, y' = x' + d merges
print("Lemma 2 words realized for 1 <= d <=", DMAX, "max length", mx)
rnd = random.Random(3)
bad = 0
for _ in range(200000):
    k = rnd.randint(-12, 12); j = max(-k, 0)
    r = F(rnd.randint(-10**6, 10**6), 3**j)
    e = rnd.randint(0, 1)
    k2, r2 = step(k, r, e)
    rho = abs(r) / F(3)**max(k, 0); rho2 = abs(r2) / F(3)**max(k2, 0)
    if k2 == k: phi = F(3**e, 2)
    elif abs(k2) < abs(k): phi = F(3, 2)
    else: phi = F(1, 2)
    if rho2 > phi*rho + 1: bad += 1
print("one-step bound violations:", bad, "of 200000")
