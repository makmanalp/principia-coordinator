#!/usr/bin/env python3
"""Dingus131: does the class meet S = sparse Nat.size paperRequests at cell h?  ALL 18,822 rays, ALL members (affine).
For each ray, the members of the class on it are n = n0 + N*n' (n' >= 0); the source is s0 + ds*n'.  Walk the letters
fixed on that progression; DROP at clock j means T^j(s) < s for every n' (value and slope) with j <= bit length of s0,
so `drops s (Nat.size s) s = true` for every such member: the ray is not live on the class.
Rays decoded from the landed TriplingMersenneSupport.lean with work/audit-R3/decode.py (data only).  Python stdlib.
usage: sall.py <TriplingMersenneSupport.lean> h1 h2 ..."""
import sys
from math import gcd
sys.path.insert(0, '../audit-R3')
from decode import load
from split import setup
rays = load(sys.argv[1]); assert len(rays) == 18822
for h in [int(a) for a in sys.argv[2:]]:
    c = setup(h); B0 = c['B0']; kstep = 1 << (h + 50); assert c['dB'] == 144 * kstep
    hit = 0; undet = []; worst = None; three = {}
    for i, (sb, ss, pb, ps) in enumerate(rays):
        assert ps % 144 == 0 and pb % 144 == 10 and B0 >= pb
        d = ps // 144; q0 = (B0 - pb) // 144; g = gcd(kstep, d)
        if q0 % g: continue
        N = d // g
        n0 = (-(q0 // g) * pow(kstep // g, -1, N)) % N if N > 1 else 0
        B = B0 + c['dB'] * n0; assert (B - pb) % ps == 0
        s0 = sb + ss * ((B - pb) // ps); ds = ss * (kstep // g)
        hit += 1
        v, dv = s0, ds; j = 0; drop = None
        while True:
            if 0 < v < s0 and dv <= ds: drop = j; break
            if dv & 1: break
            if v & 1 == 0: v, dv = v >> 1, dv >> 1
            else: v, dv = (3 * v + 1) >> 1, 3 * dv >> 1
            j += 1
        if drop is None or drop > s0.bit_length():
            undet.append((i, drop, s0.bit_length(), j))
        else:
            mg = s0.bit_length() - drop
            if worst is None or mg < worst[0]: worst = (mg, i, drop, s0.bit_length())
        if i in (0, 12172, 13203): three[i] = (drop, s0.bit_length())
    print("h=%2d rays hit %3d | not shown to drop: %s | least margin (size-drop clock, ray, clock, size): %s | rays 0/12172/13203 (clock,size): %s" % (
        h, hit, undet if undet else 'NONE -> class misses S', worst, three))
