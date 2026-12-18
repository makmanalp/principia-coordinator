#!/usr/bin/env python3
"""Dingus131: three ways to finish the lower arm on a sub-class of the class at cell h (Python stdlib).
Track, as affine forms in the member index n (w = w0 + 243*2^50*n), from clock h+4 on:
  low = T^(h+4+s)(B)           (lower arm, starts at 3^m w + 1 + e)
  up  = T^(h+4+s)(9B-1)        (upper arm, starts at the peak x_0 = 3^(h+2) w - 1)
  sib = T^(m+s)(2^m w - 1)     (the lower-arm sibling, starts at its peak 3^m w - 1; cashed iff K(2^m w - 1) <= B)
Leaf types at depth D (D free bits of n beyond the 50 fixed letters; D=0 means inside the fixed letters):
  CASH  K*low <= B on the node;  MERGE low == up (no Below needed);  SIB low == sib and the sibling is cashed.
usage: tri.py X h1 h2 ...   (prints per cell the first event inside the fixed letters, then exact shares by depth)
"""
import sys
from fractions import Fraction
from split import setup, T, Tn, K, t
def step(v, dv):
    if v & 1 == 0: return v >> 1, dv >> 1
    return (3 * v + 1) >> 1, 3 * dv >> 1
def run(h, X, verbose=True):
    c = setup(h); w0, st, m = c['w0'], c['step'], c['m']; B0, dB = c['B0'], c['dB']
    low = (c['L0'], c['dL']); up = (3 ** (h + 2) * w0 - 1, 3 ** (h + 2) * st); sib = (3 ** m * w0 - 1, 3 ** m * st)
    assert Tn(9 * B0 - 1, h + 4) == up[0] and Tn((1 << m) * w0 - 1, m) == sib[0]
    sibcash = K * ((1 << m) * w0 - 1) <= B0 and K * (1 << m) * st <= dB
    ev = None
    for s in range(t + 1):
        if ev is None:
            if K * low[0] <= B0 and K * low[1] <= dB: ev = ('CASH', s)
            elif low == up: ev = ('MERGE', s)
            elif low == sib and sibcash: ev = ('SIB', s)
        if s == t: break
        low, up, sib = step(*low), step(*up), step(*sib)
    if ev is not None:
        return ev, sibcash, None, None
    # free bits
    cnt = {'CASH': [0] * (X + 1), 'MERGE': [0] * (X + 1), 'SIB': [0] * (X + 1)}; leaves = []
    stack = [(low, up, sib, 0, 0)]
    while stack:
        low, up, sib, D, r = stack.pop()
        kind = None
        if K * low[0] <= B0 + dB * r and K * low[1] <= dB << D: kind = 'CASH'
        elif low == up: kind = 'MERGE'
        elif low == sib and sibcash: kind = 'SIB'
        if kind: cnt[kind][D] += 1; leaves.append((D, r, kind)); continue
        if D == X: continue
        for bit in (0, 1):
            nxt = []
            for v, dv in (low, up, sib):
                nxt.append(step(v + dv * bit, 2 * dv))
            stack.append((nxt[0], nxt[1], nxt[2], D + 1, r + (bit << D)))
    return None, sibcash, cnt, leaves
if __name__ == '__main__':
    X = int(sys.argv[1])
    for h in [int(a) for a in sys.argv[2:]]:
        ev, sibcash, cnt, leaves = run(h, X)
        if ev: print("h=%2d  inside the fixed letters: %s at s=%d   (lower sibling cashed: %s)" % (h, ev[0], ev[1], sibcash)); continue
        tot = lambda kind, x: sum(Fraction(cnt[kind][D], 1 << D) for D in range(x + 1))
        xs = [x for x in (4, 8, 12, 16, 20, 24) if x <= X]
        print("h=%2d  sibling cashed: %s | open share at X=%s: %s | by kind at X=%d: CASH %.4f MERGE %.4f SIB %.4f | leaves %d" % (
            h, sibcash, xs, ' '.join('%.4f' % float(1 - tot('CASH', x) - tot('MERGE', x) - tot('SIB', x)) for x in xs),
            X, float(tot('CASH', X)), float(tot('MERGE', X)), float(tot('SIB', X)), len(leaves)))
