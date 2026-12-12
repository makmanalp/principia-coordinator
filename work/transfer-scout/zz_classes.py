#!/usr/bin/env python3
"""Dingus27: which residues of h mod 32 are paid (size price) for consecutive h near 2^40:
single helper (depth K1) vs two-helper zigzag (depth K2). Counts out of 9 consecutive samples per residue (h mod 3 varies)."""
import sys, os
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from charge import orbit, preds
def single(B, K):
    oAB = {}
    for v, s, t in orbit(9 * B - 1, K): oAB.setdefault(v, (s, t))
    for x, j, b in orbit(B, K):
        for c, i, a in preds(x, K, B - 1):
            if c >= B: continue
            for y, i2, a2 in orbit(9 * c - 1, K):
                if y in oAB:
                    j2, b2 = oAB[y]
                    if (i2 - j2, a2 - b2) == (i - j, a - b): return True
                    break
    return False
def double(B, K):
    oAB = {}
    for v, s, t in orbit(9 * B - 1, K): oAB.setdefault(v, (s, t))
    for x, j, b in orbit(B, K):
        for c1, i, a in preds(x, K, B - 1):
            if c1 >= B: continue
            for x2, j2, b2 in orbit(9 * c1 - 1, K):
                for c2, i2, a2 in preds(x2, K, B - 1):
                    if c2 >= B or c2 == c1: continue
                    for y, i3, a3 in orbit(9 * c2 - 1, K):
                        if y in oAB:
                            j3, b3 = oAB[y]
                            if (i3 - j3, a3 - b3) == (i - j + i2 - j2, a - b + a2 - b2 - 2): return True
                            break
    return False
K1, K2 = int(sys.argv[1]), int(sys.argv[2]); base = 1 << 40
s = Counter(); d = Counter()
for h in range(base, base + 288):
    B = 82 + 576 * h
    if single(B, K1): s[h % 32] += 1
    if double(B, K2): d[h % 32] += 1
print("single K=%d: fully paid residues mod 32:" % K1, sorted(r for r in s if s[r] == 9), "partial:", sorted((r, s[r]) for r in s if s[r] < 9))
print("double K=%d: fully paid residues mod 32:" % K2, sorted(r for r in d if d[r] == 9), "partial:", sorted((r, d[r]) for r in d if d[r] < 9))
print("neither:", sorted(r for r in range(32) if r not in s and r not in d))
