#!/usr/bin/env python3
"""Lean-ready Merged statements for the shallowest merged leaves of a tree.  Dingus30, stdlib, exact.
Usage: python3 -I cert_m.py NAME Bc Bs [--sub r m] [--top n]
For each merged class t = r + 2^d s prints B(s) = c + e s and the affine identity T^j(B) = T^j(9B-1) = a + b s (j = v2(e)),
recomputed here by forced shortcut steps on both forms (so it holds for every s >= 0)."""
import sys
def opt(name, n, default=None):
    if name in sys.argv:
        i = sys.argv.index(name); return sys.argv[i + 1:i + 1 + n]
    return default
NAME, Bc, Bs = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); sub = opt('--sub', 2); top = int(opt('--top', 1, ['6'])[0])
t0, tm = (int(sub[0]), int(sub[1])) if sub else (0, 1)
def run(c, e):
    j = 0
    while e % 2 == 0:
        c, e = ((3 * c + 1) // 2, 3 * e // 2) if c % 2 else (c // 2, e // 2); j += 1
    return c, e, j
L = []
for l in open(NAME + '.classes.tsv'):
    w = l.split('\t')
    if l.startswith('#') or w[4].strip() != 'merged': continue
    L.append((int(w[1]), int(w[2])))
L.sort()
print('# %s: %d merged leaves listed in the TSV; total mass of the listed leaves %.6f of the ray parameter' % (NAME, len(L), sum(2.0**-d for d, r in L)))
for d, r in L[:top]:
    c, e = Bc + Bs * (t0 + tm * r), Bs * tm << d
    x, y = run(c, e), run(9 * c - 1, 9 * e)
    assert x == y, (x, y)
    print('t = %d + %d s (depth %d): B(s) = %d + %d s ;  T^%d(B) = T^%d(9B-1) = %d + %d s' % (t0 + tm * r, tm << d, d, c, e, x[2], x[2], x[0], x[1]))
