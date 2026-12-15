#!/usr/bin/env python3
"""Symbolic #OLD per shard (no enumeration): the congruences are classes mod powers of two, so any two are nested
or disjoint; drop every class contained in a coarser listed one and add up the sizes of the rest.
usage: python3 -I b19_oldcount.py GRID.tsv.gz R [R ...]"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import b19_ref as R
G = R.load(sys.argv[1])
for r in map(int, sys.argv[2:]):
    # classes of t = r + 256k restricted to the shard, as (residue of t, modulus) with modulus >= 256, < 2^37 window
    cl = set()
    for a, m in G['masks']:
        if (a - r) % min(m, 256): continue
        cl.add((a % m, m) if m > 256 else (r, 256))
    keep = []
    for a, m in sorted(cl, key=lambda x: x[1]):
        if not any((a - b) % n == 0 for b, n in keep):   # n <= m, so this says class (a,m) lies inside (b,n)
            keep.append((a, m))
    W = 256 << 29
    assert all(m <= W for a, m in keep), 'a class finer than the shard window needs the range test'
    print(256*G['row'] + r, 29, sum(W // m for a, m in keep), 'distinct maximal classes', len(keep), 'of compatible', len(cl))
