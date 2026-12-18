#!/usr/bin/env python3
"""Dingus132: do the MEET(h) arm-merge classes of cells 7..18 (famap.py) have members in S = sparse Nat.size paperRequests?
All 18,822 request rays, decoded with our work/audit-R3/decode.py from the landed TriplingMersenneSupport.lean (data only).
For CLASSES sampled classes per cell (join within 200 letters) and the 3 least members of each: member in S iff some ray
containing it has a source that stays >= itself for bit-length+1 steps (same reading as work/tower21-split/smem.py).
usage: meet_s.py <TriplingMersenneSupport.lean> [CLASSES=40] [SEED=1]"""
import sys, os, random
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'audit-R3'))
from decode import load
from famap import T, join, crt
rays = load(sys.argv[1]); assert len(rays) == 18822 and rays[0] == (615, 576, 154, 144)
NC = int(sys.argv[2]) if len(sys.argv) > 2 else 40
rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
def survives(n):
    x = n
    for _ in range(n.bit_length() + 1):
        if 0 < x < n: return False
        x = T(x)
    return True
def live_rays(B):
    return [i for i, (sb, ss, pb, ps) in enumerate(rays)
            if ps > 0 and B >= pb and (B - pb) % ps == 0 and survives(sb + ss * ((B - pb) // ps))]
bmax = 200
print(" h | classes | members tested | members in S | classes with a member in S | example (s, X mod 2^s, member index, live rays)")
for h in range(7, 19):
    E = h + 2; m = (h - 2) // 2; e = 1 - (h & 1); D = E - m
    classes = {}
    while len(classes) < NC:
        X = rng.getrandbits(bmax + 80) | 1 | (1 << (bmax + 80))
        s1 = join(3 ** D * X - 1, X - 1, bmax, D)
        if s1 is None: continue
        s2 = join(X + 1 + e, X - 1, bmax)
        if s2 is None: continue
        s = max(s1, s2); classes[(s, X % (1 << s))] = 1
    tested = inS = cS = 0; ex = None
    for (s, Xr) in sorted(classes):
        wr = (Xr * pow(3, -m, 1 << s)) % (1 << s); w3 = (17 * pow(2, -h, 243)) % 243
        w0 = crt(wr, 1 << s, w3, 243); any_ = False
        for q in range(3):
            w = w0 + q * (243 << s); B = 10 + 144 * (((1 << h) * w - 17) // 243)
            a, b = B, 9 * B - 1
            for _ in range(h + 4 + s): a = T(a); b = T(b)
            assert a == b
            lr = live_rays(B); tested += 1
            if lr:
                inS += 1; any_ = True
                if ex is None: ex = (s, Xr, q, lr[:4])
        cS += any_
    print("%2d | %d | %d | %d | %d | %s" % (h, len(classes), tested, inS, cS, ex))
