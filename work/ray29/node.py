#!/usr/bin/env python3
"""Test one class t0 mod 2^h of ray 29: walk the bits of t0 from the root, searching helpers at every node.
Usage: python3 -I node.py t0 h [cap]"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from engine import *
def expand(F, SX, SY, t0, h, cap, log=None, imax=None):
    """closure: search helpers at every vertex of both sides; returns True if the sides meet"""
    for side_set, other in ((SX, SY), (SY, SX)):
        queue = list(side_set)
        while queue:
            vtx = queue.pop(0)
            for f, d, side, idx in F.search(vtx[0], vtx[1], t0, h, imax):
                F.check_helper(f, d, idx, t0, h)
                a = T(f, d); b = T(9 * f - 1, 9 * d)
                a, b = (a[0], a[1]), (b[0], b[1])
                assert (a if side == 0 else b) == vtx
                o = b if side == 0 else a
                if o not in side_set and len(side_set) < cap:
                    side_set[o] = (vtx, f, d, idx); queue.append(o)
                    if log is not None: log.append((h, t0, f, d, idx))
                if o in other: return True
    return False
def run(t0, h, cap=30, verbose=True):
    F = Finder()
    X, Y = arms(0, 0); SX = {X: None}; SY = {Y: None}
    for d in range(h + 1):
        r = t0 % 2**d
        if d:
            bit = (t0 >> (d - 1)) & 1
            SX = {child(vv, bit): p for vv, p in SX.items()}; SY = {child(vv, bit): p for vv, p in SY.items()}
            assert arms(r, d)[0] in SX and arms(r, d)[1] in SY
        t = time.time()
        if set(SX) & set(SY) or expand(F, SX, SY, r, d, cap):
            if verbose: print('CLOSED at depth', d, 'class', r, 'mod 2^%d' % d, '|SX|,|SY| =', len(SX), len(SY))
            return d
        if verbose: print('depth', d, 'class', r, 'open; |SX|,|SY| =', len(SX), len(SY), 'last tree nodes', F.nodes, '%.2fs' % (time.time() - t))
    return None
if __name__ == '__main__':
    run(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 30)
