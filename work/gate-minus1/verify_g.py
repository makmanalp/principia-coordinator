#!/usr/bin/env python3 -I
"""Dingus49: literal-iteration replay (no forms) of the K partner g(v) = G0 + G1 v found by partner2.py.
Claim: for every integer v >= 0 with d = v2(u) >= D1, u = 3^34 v + A1 = 2^d w:
   T^(39+d)(g) = w = T^(32+d)(9B-1),     T^(39+d)(9g-1) = 3^(d-2) w - 1 = T^(32+d)(B),
so Q(P,g(v)) <-> Q(P,B(v)) for every T-invariant P (both halves of every sibling, witnesses included).
Also: the same for arbitrary helpers given as (c0, slope, a, r) on the command line."""
import random, sys
A = 126768278387294290; S = 2 ** 32 * 3 ** 16; A1 = 11434924882485926; M = 3 ** 34
def T(n): return n // 2 if n % 2 == 0 else (3 * n + 1) // 2
def it(n, k):
    for _ in range(k): n = T(n)
    return n
def v2(n):
    k = 0
    while n % 2 == 0: n //= 2; k += 1
    return k
def member(d, rng, r4=None):
    w3 = A1 * pow(2, -d, M) % M
    cands = [x for x in range(w3, w3 + 4 * M, M) if x % 2 == 1 and (r4 is None or x % 4 == r4)]
    w = rng.choice(cands) + 4 * M * rng.randrange(0, 10 ** 6)
    u = w << d
    assert (u - A1) % M == 0
    if u < A1: return member(d, rng, r4)
    return (u - A1) // M, w
def check(G0, G1, a, r, D1, label):
    rng = random.Random(49)
    assert G0 % 2304 == 2098 and G1 % 2304 == 0 and G0 % 9 == 1
    assert 0 < G0 < (A << 30) and 0 < G1 <= (S << 30)
    print("%s: g = %d + %d v; g0/A = %.3f, slope/S = %s = %.3f (< 2^30 = %d); 2098 mod 2304" % (label, G0, G1, G0 / A, "2^%d*3^%d" % (v2(G1) - 32, len([1 for i in range(60) if G1 % 3 ** (i + 1) == 0]) - 16), G1 / S, 2 ** 30))
    n = fails = 0; first_ok = None
    for d in list(range(1, 140)) + [257, 700, 1001, 3001]:
        ok = True
        for r4 in (1, 3):
            for _ in range(3):
                v, w = member(d, rng, r4)
                Bv, g = A + S * v, G0 + G1 * v
                assert v2(M * v + A1) == d and g < (Bv << 30) and g % 2304 == 2098 and Bv % 576 == 82
                up = it(9 * Bv - 1, 32 + d); lo = it(Bv, 32 + d)
                gu = it(g, a + d); gl = it(9 * g - 1, a + d)
                if d + r >= 0:
                    good = up == w == gu and gl == 3 ** (d + r) * w - 1 and (d < 2 or lo == 3 ** (d - 2) * w - 1)
                else: good = False
                ok = ok and good; n += 1
        if ok and first_ok is None: first_ok = d
        if not ok:
            if first_ok is not None: fails += 1
            first_ok = None
    print("   T^(%d+d)(g) = w and T^(%d+d)(9g-1) = 3^(d%+d) w - 1 hold for every tested d >= %s (d <= 139, 257, 700, 1001, 3001; both classes of w mod 4, %d checks; failures after first success: %d)" % (a, a, r, first_ok, n, fails))
    return first_ok
if __name__ == "__main__":
    if len(sys.argv) > 1:
        G0, G1, a, r = map(int, sys.argv[1:5]); check(G0, G1, a, r, None, "helper")
    else:
        check(35487004778625621588274, 51755759898040914149376, 39, -2, 15, "K partner g (o=11)")
