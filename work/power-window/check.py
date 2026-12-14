#!/usr/bin/env python3 -I
"""Dingus48: exact-integer replay of the half-sibling lemma with the helper f*(v) = X + Y v.
For integer v >= 0 put u = 3^34 v + A1 = 2^d w (w odd).  Claim, for d >= D1 and w = (-1)^d mod 4:
  T^(a+d)(f*) = w = T^(32+d)(9B-1)   and   T^(b+d+2)(9f*-1) = (3^(d-2) w - 1)/4 = T^(34+d)(B),
so Q(P, f*(v)) => Q(P, B(v)) for every T-invariant P.  Literal iteration, no forms."""
import random
A = 126768278387294290; S = 2 ** 32 * 3 ** 16; A1 = 11434924882485926; M = 3 ** 34
X = 134284325848828455769813810; Y = 195845982777569926302400512
def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2
def it(n, k):
    for _ in range(k):
        n = T(n)
    return n
def v2(n):
    k = 0
    while n % 2 == 0:
        n //= 2; k += 1
    return k
assert Y * 3 ** 12 == S * 2 ** 49 and X % 2304 == 2098 and Y % 2304 == 0 and X % 9 == 1 and Y % 9 == 0
assert 0 < X < A << 30 and 0 < Y <= S << 30
# clocks a, b: found at one point, then tested at all others
random.seed(48)
def member(d, sign_ok=True):
    """integer v >= 0 with v2(u) = d and w = (-1)^d mod 4 (or the other class when sign_ok is False)."""
    r4 = (1 if d % 2 == 0 else 3) if sign_ok else (3 if d % 2 == 0 else 1)
    w3 = A1 * pow(2, -d, M) % M
    w = next(x for x in range(w3, w3 + 4 * M, M) if x % 4 == r4)
    w += 4 * M * random.randrange(1, 10 ** 6)
    u = w << d
    assert (u - A1) % M == 0 and u > A1
    return (u - A1) // M, w
v, w = member(40)
a = next(i for i in range(400) if it(X + Y * v, i + 40) == w)
b = next(i for i in range(400) if it(9 * (X + Y * v) - 1, i + 42) == (3 ** 38 * w - 1) // 4)
print("clocks: a = %d (T^(a+d)(f*) = w), b = %d (T^(b+d+2)(9f*-1) = (3^(d-2) w - 1)/4); Y/S = 2^49/3^12; f* = 2098 mod 2304" % (a, b))
n = 0; dmin = None
for d in list(range(5, 131)) + [257, 700, 1001]:
    good = True
    for _ in range(6):
        v, w = member(d)
        Bv, f = A + S * v, X + Y * v
        assert v2(M * v + A1) == d and f < Bv << 30 and f % 9 == 1 and Bv % 9 == 1
        up = it(9 * Bv - 1, 32 + d); lo = it(Bv, 34 + d)
        fl = it(f, a + d); fu = it(9 * f - 1, b + d + 2)
        ok = up == w and fl == w and lo == fu == (3 ** (d - 2) * w - 1) // 4 if d >= 2 else False
        good = good and ok; n += 1
    if good and dmin is None:
        dmin = d
    if not good:
        dmin = None
print("identity holds for every tested d from D1 = %s on (d = D1..130, 257, 700, 1001; 6 random v each, %d checks in all)" % (dmin, n))
# the other half: the same clocks do not join (negative control), and the witnesses' side
bad = 0
for d in (20, 41, 99):
    v, w = member(d, sign_ok=False)
    Bv, f = A + S * v, X + Y * v
    bad += it(Bv, 34 + d) == it(9 * f - 1, b + d + 2)
print("other half (w = -(-1)^d mod 4): same clocks join in %d of 3 tests (expected 0)" % bad)
