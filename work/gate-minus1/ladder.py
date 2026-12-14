#!/usr/bin/env python3 -I
"""Dingus49: the ladder E_j(w): P(w) <-> P(3^j w - 1) and its free links, exact integers.
(1) Q(c) is E_(v2(c)+2)(odd part of c): T^(h+2)(4c-1) = 3^(h+2) q - 1 = T^h(9c-1) for c = 2^h q.
(2) power-window: T^(32+d)(9B-1) = w, T^(32+d)(B) = 3^(d-2) w - 1 (u = 3^34 v + A1 = 2^d w, d >= 4).
(3) free links: for delta = 1..DMAX and clocks a <= AMAX, all classes c mod 2^a (c odd) on which
    T^a(c - 1) = T^a(3^delta c - 1) as affine maps in c (equal slope and constant).  Reports the minimal classes.
(4) x ~ 3x-1 for every x >= 1 is equivalent to Collatz-type connectedness: checks the descent n -> (n+1)/2^v2(n+1)."""
import sys, random
from fractions import Fraction as Fr
A = 126768278387294290; S = 2 ** 32 * 3 ** 16; A1 = 11434924882485926; M = 3 ** 34
def T(n): return n // 2 if n % 2 == 0 else (3 * n + 1) // 2
def it(n, k):
    for _ in range(k): n = T(n)
    return n
rng = random.Random(49)
n1 = 0
for _ in range(20000):
    h = rng.randrange(0, 60); q = 2 * rng.randrange(0, 10 ** 12) + 1; c = q << h
    assert it(4 * c - 1, h + 2) == 3 ** (h + 2) * q - 1 == it(9 * c - 1, h) and it(4 * c, h + 2) == q; n1 += 1
print("(1) Q(c) = E_(v2(c)+2)(odd part): %d random (h, q), 0 failures" % n1)
n2 = 0
for d in list(range(4, 200)) + [500, 1500]:
    for _ in range(4):
        w3 = A1 * pow(2, -d, M) % M
        w = w3 + M * rng.randrange(0, 10 ** 6)
        if w % 2 == 0: w += M
        u = w << d
        if u < A1: continue
        v = (u - A1) // M; B = A + S * v
        assert it(9 * B - 1, 32 + d) == w and it(B, 32 + d) == 3 ** (d - 2) * w - 1; n2 += 1
print("(2) Q(B(v)) = E_(d-2)(w): %d checks, d = 4..199, 500, 1500, 0 failures" % n2)
# (3) affine maps: state = (slope numerator exponent o, constant as Fraction) after a steps on class r mod 2^a
AMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 16
DMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 6
def word(x0, a):
    """parities of the first a steps for x = x0 mod 2^a"""
    out = []; x = x0
    for _ in range(a):
        out.append(x & 1); x = T(x)
    return out
def aff(p):
    """T^a(x) = (3^o x + cst)/2^a along the parity word p: returns (o, cst)"""
    o = 0; cst = 0
    for i, b in enumerate(p):
        if b: cst = 3 * cst + (1 << i); o += 1
    return o, cst
for delta in range(1, DMAX + 1):
    minimal = []
    for a in range(1, AMAX + 1):
        mod = 1 << a
        for c in range(1, mod, 2):
            if any((c - r) % m == 0 for r, m in minimal): continue
            pX = word((c - 1) % mod, a); pY = word((3 ** delta * c - 1) % mod, a)
            oX, kX = aff(pX); oY, kY = aff(pY)
            # T^a(c-1) = (3^oX (c-1) + kX)/2^a ; T^a(3^delta c - 1) = (3^oY (3^delta c - 1) + kY)/2^a
            if oX == oY + delta and kX - 3 ** oX == kY - 3 ** oY:
                minimal.append((c, mod))
    dens = sum(Fr(1, m) for r, m in minimal)
    by = {}
    for r, m in minimal: by[m] = by.get(m, 0) + 1
    print("(3) delta = %d: free merges T^a(c-1) = T^a(3^%d c-1), a <= %d: %d minimal classes, density %.5f of odd c counted in all c (x2 for odd c); first %s; classes per modulus %s"
          % (delta, delta, AMAX, len(minimal), float(dens), minimal[:3], sorted(by.items())))
# (4) descent
bad = 0
for n in range(3, 200001, 2):
    k = 0; x = n + 1
    while x % 2 == 0: x //= 2; k += 1
    if not (x < n and it(n, k) == 3 ** k * x - 1): bad += 1
print("(4) every odd n > 1 is 2^k x - 1 with x < n and T^k(n) = 3^k x - 1: so 'E_k(x) for all k, x' gives n ~ x < n; odd n < 200001, failures %d" % bad)
