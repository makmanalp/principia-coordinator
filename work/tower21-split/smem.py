#!/usr/bin/env python3
"""Dingus131: membership of class members in S = sparse Nat.size paperRequests, through ALL 18,822 request rays.
Rays are decoded from the landed TriplingMersenneSupport.lean with our decoder work/audit-R3/decode.py (data only).
usage: smem.py <path to TriplingMersenneSupport.lean> [MEMBERS=40]"""
import sys
sys.path.insert(0, '../audit-R3')
from decode import load
from split import setup, T
from collections import Counter
rays = load(sys.argv[1]); MEM = int(sys.argv[2]) if len(sys.argv) > 2 else 40
assert len(rays) == 18822 and rays[0] == (615, 576, 154, 144)
def survives(n):
    x = n
    for _ in range(n.bit_length() + 1):
        if 0 < x < n: return False
        x = T(x)
    return True
def rays_of(B):
    out = []
    for i, (sb, ss, pb, ps) in enumerate(rays):
        if ps > 0 and B >= pb and (B - pb) % ps == 0:
            out.append((i, sb + ss * ((B - pb) // ps)))
    return out
print("stride structure: parentStride/144 values:", sorted(Counter(ps // 144 for _, _, _, ps in rays).items())[:40])
print(" h | members on >1 ray | in S via ray 0 | in S via another ray (ray ids) ; of %d least members" % MEM)
for h in range(19, 96):
    c = setup(h); multi = s0 = sother = 0; ids = Counter(); lastS = -1
    for n in range(MEM):
        w = c['w0'] + c['step'] * n; B = c['Bof'](w)
        rs = rays_of(B)
        if len(rs) > 1: multi += 1
        live = [i for i, src in rs if survives(src)]
        if 0 in live: s0 += 1
        if any(i for i in live): sother += 1; ids.update(i for i in live if i)
        if live: lastS = n
    print("%3d  rays>1: %2d  S(ray0): %2d  S(other): %2d %s  last member in S: n=%d" % (h, multi, s0, sother, dict(ids), lastS))
