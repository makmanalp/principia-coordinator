#!/usr/bin/env python3
"""Keep-superset on the two (2,18) owner progressions (nodes 2143, 2526).  Dingus75, stdlib, exact integers.
Reuses the catalogue reader and keep_superset of ../k16-challenge/keep.py (Dingus73, ours) unchanged: the part before FAM.
Usage: python3 -I keep18.py LEAN_DIR   (work/data/floor-eligibility-lean)"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(here, '..', 'k16-challenge', 'keep.py')).read().split('\nFAM = ')[0]
G = {}; exec(compile(src, 'keep.py', 'exec'), G)
keep_superset = G['keep_superset']
FAM = [('node 2143 owner', 541234, 1119744), ('node 2526 owner', 21597490, 35831808)]
for name, o, s in FAM:
    assert o % 2304 == 2098 and s % 2304 == 0
    r = keep_superset(o, s)
    print('%s: %d + %d t : Keep-superset hits %d' % (name, o, s, len(r)))
    for h in r: print('    %s %s[%d] on t = %d mod %d' % h)
