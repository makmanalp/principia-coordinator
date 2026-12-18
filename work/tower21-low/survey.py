#!/usr/bin/env python3
"""Dingus135: per cell h = 7..18, sample merge classes (uniform 2-adic X, join within BMAX letters) and test every request ray
for a forced non-contracting source prefix (tl.certs).  Prints per-cell counts and the certificate with the smallest s.
usage: survey.py [NX=6000] [BMAX=200] [SEED=1] [OUT=survey.json]"""
import sys, random, json
from collections import Counter
from tl import *
NX = int(sys.argv[1]) if len(sys.argv) > 1 else 6000
BMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 200
rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
OUT = sys.argv[4] if len(sys.argv) > 4 else None
rays = load_rays(); best = {}
print(" h | X sampled | merge classes | share | classes with a cert | of those via ray 0 | cert rays (top) | smallest-s cert (s, R, ray, a)")
for h in range(7, 19):
    classes = {}
    for _ in range(NX):
        X = rng.getrandbits(BMAX + 80) | 1 | (1 << (BMAX + 80))
        s = meet(h, X, BMAX)
        if s is not None: classes.setdefault((s, X % (1 << s)), 0); classes[(s, X % (1 << s))] += 1
    nm = sum(classes.values()); withc = 0; via0 = 0; rc = Counter(); bst = None; allc = []
    for (s, R) in sorted(classes):
        cs = certs(h, s, R, rays)
        if cs:
            withc += 1; via0 += any(c['ray'] == 0 for c in cs); rc.update(c['ray'] for c in cs)
            c0 = min(cs, key=lambda c: c['a']); allc.append((s, R, [c['ray'] for c in cs]))
            if bst is None or (s, c0['a']) < (bst[0], bst[2]['a']): bst = (s, R, c0)
    best[h] = dict(sampled=NX, merges=nm, classes=len(classes), with_cert=withc, via0=via0,
                   best=None if bst is None else dict(s=bst[0], R=bst[1], cert=bst[2]), certs=allc)
    print("%2d | %d | %d | %.4f | %d | %d | %s | %s" % (h, NX, len(classes), nm / NX, withc, via0, rc.most_common(4),
          None if bst is None else (bst[0], bst[1], bst[2]['ray'], bst[2]['a'])), flush=True)
if OUT: json.dump(best, open(OUT, 'w'))
