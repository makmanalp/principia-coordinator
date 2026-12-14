#!/usr/bin/env python3 -I
"""Dingus48: sibling replay along t0 with the upper root's helper class (zero_helpers.tsv from twophase.py).
For each depth d: children of S_{d+1} (u = 2^d w, w odd) down to C levels; a node is closed when the lower
root's form equals the form of a partner label of a helper whose other label is the upper root's form (helper
edge + thread identification, both valid from depth <= d).  Sound for 'closed'; 'open' is relative to this sub-pool.
usage: halfsib.py zero_helpers.tsv [C] [DMAX]"""
import sys
from fractions import Fraction
A = 126768278387294290; S = 2 ** 32 * 3 ** 16; A1 = 11434924882485926
D = 3 ** 34
C = int(sys.argv[2]) if len(sys.argv) > 2 else 6
DMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 700

def norm(c, Y):
    while Y % 2 == 0:
        if c % 2 == 0:
            c //= 2; Y //= 2
        else:
            c = (3 * c + D) // 2; Y = 3 * Y // 2
    return c, Y

def step(c, Y):
    return (c // 2, Y) if c % 2 == 0 else ((3 * c + D) // 2, 3 * Y)

lab = {}
for line in open(sys.argv[1]):
    if line.startswith("#"):
        continue
    w = line.split("\t"); X, Y, arm = int(w[0]), int(w[1]), int(w[2])
    if w[5] == "0":
        continue
    x, y = ((X, Y), (9 * X - 1, 9 * Y))[1 - arm]
    lab[(X, Y, 1 - arm)] = (norm(D * x - y * A1, y), max(int(w[3]), int(w[6])), w[5], w[7].strip())
lo = norm(D * A - S * A1, S)
forms = {k: v[0] for k, v in lab.items()}
print("partner labels: %d; levels C = %d; depth range to %d" % (len(lab), C, DMAX))
rows = []; users = {}
for d in range(0, DMAX + 1):
    if d >= 12:
        act = [(k, f) for k, f in forms.items() if lab[k][1] <= d]
        nodes = [(norm(lo[0] + lo[1], 2 * lo[1]), [(k, norm(c + Y, 2 * Y)) for k, (c, Y) in act], 0)]
        closed = [Fraction(0)] * (C + 1); zero_path = None
        for lev in range(1, C + 1):
            nxt = []
            for r, fs, path in nodes:
                for b in (0, 1):
                    r2 = norm(r[0] + b * r[1], 2 * r[1])
                    f2 = [(k, norm(c + b * Y, 2 * Y)) for k, (c, Y) in fs]
                    hit = [k for k, f in f2 if f == r2]
                    p2 = path | (b << (lev - 1))
                    if hit:
                        closed[lev] += Fraction(1, 2 ** lev)
                        for k in hit:
                            users[k] = users.get(k, 0) + 1
                        if p2 == 0 and zero_path is None:
                            zero_path = lev
                    else:
                        nxt.append((r2, f2, p2))
            nodes = nxt
        tot = sum(closed)
        rows.append((d, tot, zero_path, tuple(closed[1:])))
    lo = step(*lo); forms = {k: step(*f) for k, f in forms.items()}
for d, tot, zp, cl in rows:
    if d <= 20 or d % 50 in (0, 1) or d >= DMAX - 1:
        print("d=%3d closed share of S_{d+1} within %d levels: %-7s by level %s; w = 1 (sigma = 0) closes at level %s"
              % (d, C, tot, " ".join(str(x) for x in cl), zp))
late = [r for r in rows if r[0] >= 260]
for par in (0, 1):
    sub = [r for r in late if r[0] % 2 == par]
    print("d >= 260, d = %d mod 2: %d depths; closed share values %s; share by level sets %s; w=1 path closes: %s"
          % (par, len(sub), sorted(set(str(r[1]) for r in sub)), sorted(set(" ".join(str(x) for x in r[3]) for r in sub))[:3],
             sorted(set(str(r[2]) for r in sub))))
print("first depth >= 12 with the whole sibling closed within %d levels: %s" % (C, next((r[0] for r in rows if r[1] == 1), None)))
print("first depth >= 12 where a positive share stays open: %s" % next((r[0] for r in rows if r[1] < 1), None))
print("helpers used (count of closed nodes):")
for k, n in sorted(users.items(), key=lambda t: -t[1])[:6]:
    print("  X=%d Y=%d partner arm %d cycle %s Delta %s: %d nodes; Y/S = %s" % (k[0], k[1], k[2], lab[k][2], lab[k][3], n, Fraction(k[1], S)))
