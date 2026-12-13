#!/usr/bin/env python3
"""Small exact checks for the marked stratum (stdlib only, no helpers, no forest).
(a) helper/buyer size ratios in our ray-29 list (work/ray29/fixed2006.helpers.tsv);
(b) Merge-only test (do x and 9x-1 meet at the same clock, as affine forms?) on the one surviving
    marked line of n-0ad55df9a4, for the buyer and for its owner, splitting the parameter 2-adically
    to a small depth. Usage: python3 -I marked.py [depth]"""
import sys
from fractions import Fraction
K = 985396197313679713038786429090260988109145643333612735294308052108841611566674913189537905706532864 + 1

def norm(a, s):
    """forced shortcut steps until the slope is odd; returns (a, s, steps)"""
    n = 0
    while s % 2 == 0:
        if a % 2: a, s = 3*a + 1, 3*s
        a //= 2; s //= 2; n += 1
    return a, s, n

def merge_tree(a, s, depth):
    """R_d of the no-helper Merge test on the line x = a + s t. Class certified iff the two arms
    coincide as affine forms after equal numbers of shortcut steps."""
    x = norm(a, s); y = norm(9*a - 1, 9*s)
    assert x[2] == y[2]
    level = [(0, (x[0], x[1]), (y[0], y[1]))]   # residue of t mod 2^d, lower arm, upper arm (odd slopes)
    out = []; closed_mass = Fraction(0); first = None
    for d in range(depth + 1):
        nxt = []; closed = 0
        for r, p, q in level:
            if p == q:
                closed += 1; closed_mass += Fraction(1, 2**d)
                if first is None: first = (r, d)
                continue
            if d == depth: continue
            for bit in (0, 1):
                f = []
                for (c, m) in (p, q):
                    c2 = c + m*bit; m2 = 2*m
                    c2, m2, _ = norm(c2, m2)
                    f.append((c2, m2))
                nxt.append((r + (bit << d), f[0], f[1]))
        open_d = len(level) - closed
        out.append((d, len(level), closed, open_d))
        level = nxt
    return out, closed_mass, first

def ratios(path, B):
    lo = None; below = 0; n = 0
    for line in open(path):
        if line.startswith('#'): continue
        c = line.split('\t'); a, s = int(c[1]), int(c[2]); n += 1
        r = min(Fraction(a, B[0]), Fraction(s, B[1]))   # inf over t >= 0 of f(t)/B(t)
        if r < 1: below += 1
        lo = r if lo is None else min(lo, r)
    return n, below, lo

if __name__ == '__main__':
    depth = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    print('K = cap+1 has', K.bit_length(), 'bits')
    n, below, lo = ratios('../ray29/fixed2006.helpers.tsv', (5004055690642, 2972033482752))
    print('ray-29 list: %d helpers, %d with inf f/B < 1, smallest inf f/B = %.1f' % (n, below, float(lo)))
    lines = {
      'marked buyer line (3,3,1)': (1923211028885266, 3043362286338048),
      'its owner (node 2526, Foot b243_136[15])': (23186861362, 36691771392),
    }
    b, o = lines['marked buyer line (3,3,1)'], lines['its owner (node 2526, Foot b243_136[15])']
    assert o[0] % 288 == 82 and ((o[0] - 82)//288) % 8 == 7 and (o[1]//288) % 8 == 0
    print('buyer/owner: const ratio %.2f, slope ratio %s' % (b[0]/o[0], Fraction(b[1], o[1])))
    for name, (a, s) in lines.items():
        out, mass, first = merge_tree(a, s, depth)
        print(name, 'x = %d + %d t' % (a, s))
        print('  d: classes closed open   ', ' '.join('%d:%d/%d/%d' % t for t in out if t[0] % 2 == 0 or t[0] == depth))
        print('  Merged mass to depth %d = %.6f; first Merged class: %s' % (depth, float(mass), first))
