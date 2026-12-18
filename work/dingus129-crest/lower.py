#!/usr/bin/env python3
"""Dingus129: the lower arm next to a sibling peak. L = T^(h+4)(B) = 3^m w + 1 + e and x = 3^m w - 1 (peak of
U = 2^m w - 1, m = floor((h-2)/2), e = 1 - h%2), so L = x + 2 + e: pair-chain start (0,2) (h odd) or (0,3) (h even).
Exact share of even x mod 2^s with T^s(x) = T^s(x+c) on the whole class, c = 2, 3 (DFS). Then replay on parents.
usage: lower.py [S=20]"""
import sys, random
from fractions import Fraction
def T(n): return n >> 1 if n & 1 == 0 else (3 * n + 1) >> 1
def Tn(n, j):
    for _ in range(j): n = T(n)
    return n
def absorbed(c, S):
    out = []; stack = [(0, 1)]
    while stack:
        r, b = stack.pop()
        if all(Tn(x, b) == Tn(x + c, b) for x in (r + (1 << b), r + (2 << b), r + (5 << b))):
            out.append((r, b)); continue
        if b == S: continue
        stack.append((r, b + 1)); stack.append((r + (1 << b), b + 1))
    return out
S = int(sys.argv[1]) if len(sys.argv) > 1 else 20
cls = {}
for c in (2, 3):
    ab = absorbed(c, S); cls[c] = ab
    for s in (4, 8, 12, 16, 20):
        if s <= S:
            print("c=%d  share of even x absorbed within %2d letters = %.6f" % (c, s, float(sum(Fraction(2, 1 << b) for (r, b) in ab if b <= s))))
    print("   shortest classes:", sorted(ab, key=lambda p: p[1])[:4])
# replay on actual parents: B=10+144k, 243k+17=2^h w ; check T^(h+4+b)(B) = T^(m+b)(2^m w - 1)
rnd = random.Random(3); tot = hit = bad = 0
for _ in range(20000):
    h = rnd.randrange(4, 120)
    w = (rnd.getrandbits(40) | 1)
    w += 2 * (((17 * pow(2, -h, 243) - w) * pow(2, -1, 243)) % 243)     # 2^h w = 17 mod 243, w stays odd
    assert w % 2 == 1 and ((1 << h) * w - 17) % 243 == 0
    k = ((1 << h) * w - 17) // 243; B = 10 + 144 * k
    m = (h - 2) // 2; e = 1 - (h & 1); x = 3 ** m * w - 1
    assert Tn(B, h + 4) == x + 2 + e and Tn((1 << m) * w - 1, m) == x
    tot += 1
    for (r, b) in cls[2 + e]:
        if x % (1 << b) == r:
            hit += 1
            if Tn(B, h + 4 + b) != Tn((1 << m) * w - 1, m + b): bad += 1
            break
print("parents: %d, lower arm joined to the sibling 2^m w - 1 within %d letters: %d (%.3f), failures %d" % (tot, S, hit, hit / tot, bad))
