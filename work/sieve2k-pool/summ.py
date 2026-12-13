#!/usr/bin/env python3
"""R_d table from a forest.c output and its leaf file.  Usage: python3 -I summ.py NAME OUT LEAVES > NAME.rd.tsv"""
import sys, hashlib
name, out, lv = sys.argv[1:4]
rd = {}; la = {}; head = ''
for l in open(out):
    if l.startswith(('DONE', 'PARTIAL')): head = l.strip()
    if l.startswith('R_d:'): rd = {int(x.split(':')[0]): int(x.split(':')[1]) for x in l.split()[1:]}
    if l.startswith('leaves_at_d:'): la = {int(x.split(':')[0]): int(x.split(':')[1]) for x in l.split()[1:]}
leaves = [tuple(map(int, l.split())) for l in open(lv)]
dmax = max(d for r, d in leaves)
print('# %s: %s; leaf file sha256 %s' % (name, head, hashlib.sha256(open(lv, 'rb').read()).hexdigest()))
print('# depth\tR_d (open classes visited at this depth)\tleaves at this depth')
for d in range(dmax + 1): print('%d\t%d\t%d' % (d, rd.get(d, 0), la.get(d, 0)))
deep = sorted(leaves, key=lambda z: -z[1])[:5]
print('# deepest leaves (residue mod 2^depth): ' + ', '.join('%d mod 2^%d' % z for z in deep))
