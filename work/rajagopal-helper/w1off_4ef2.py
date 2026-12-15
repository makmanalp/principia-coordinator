#!/usr/bin/env python3
"""Off-bottom check for n-4ef21df81f (Sorbet88): for every t in 193..4095 and v in 1..2000 with v != 1 mod 9,
B=2^a v-12 is not Bottom (Bottom n := n%288=244 or n%144=91 or n%288=82, TriplingNineStackedThree.lean:41), B even, B%32==20.
Also v = 1 mod 9: B%288==244."""
n = bad = 0
for t in range(193, 4096):
    a = 812 + 66*t
    m = pow(2, a, 288*16)  # B mod 288 and mod 32 depend on 2^a mod 288 (2^a v mod 288)
    for v in range(1, 2001):
        B = (m*v - 12) % (288*16)
        n += 1
        if v % 9 == 1:
            ok = B % 288 == 244
        else:
            ok = B % 2 == 0 and B % 32 == 20 and not (B % 288 == 244 or B % 144 == 91 or B % 288 == 82)
        if not ok: bad += 1
print(n, "checks,", bad, "failures")
