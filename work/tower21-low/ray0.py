#!/usr/bin/env python3
"""Dingus135: ray 0 (source 4B-1, which runs 4B-1 -> 6B-1 -> 9B-1 -> upper arm).  On cell h the source has the fixed
word 1,1,1,0,1,1^(h+1) and stands at the peak 3^(h+2) w - 1 at clock h+6 with slope 3^(h+5)/2^(h+6).  A merge class
(s, R) is certified through ray 0 iff the peak's own word keeps 3^(h+5+j_i) >= 2^(h+6+i) for all i <= s.
Sample uniform 2-adic X: death time tau of the peak word (cap BMAX), then the merge time s; count s <= tau.
usage: ray0.py [NX=100000] [BMAX=200] [SEED=1]"""
import sys, random
from tl import *
NX = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
BMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 200
rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
P3 = [3 ** j for j in range(400)]
print(" h | sampled | peak word alive at 24 / 48 / 96 letters | merges while alive | examples (s, R)")
for h in range(7, 19):
    m, e, D = cell(h); al = [0, 0, 0]; hits = []
    # check the fixed word on one member
    k0, w0 = k_class(h, 1, 1); B = 10 + 144 * k0; x = 4 * B - 1; word = []
    for _ in range(h + 6): word.append(x & 1); x = T(x)
    assert word == [1, 1, 1, 0, 1] + [1] * (h + 1) and x == 3 ** (h + 2) * w0 - 1
    for _ in range(NX):
        X = rng.getrandbits(BMAX + 80) | 1 | (1 << (BMAX + 80))
        a = 3 ** D * X - 1; j = h + 5; tau = BMAX
        for i in range(1, BMAX + 1):
            j += a & 1; a = T(a)
            if P3[j] < (1 << (h + 6 + i)): tau = i - 1; break
        al[0] += tau >= 24; al[1] += tau >= 48; al[2] += tau >= 96
        if tau >= 20:
            s = meet(h, X, tau)
            if s is not None: hits.append((s, X % (1 << s)))
    print("%2d | %d | %.4f / %.4f / %.5f | %d | %s" % (h, NX, al[0] / NX, al[1] / NX, al[2] / NX, len(hits), sorted(hits)[:3]), flush=True)
