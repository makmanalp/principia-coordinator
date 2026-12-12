#!/usr/bin/env python3
"""Merge the saved outputs of shallow.py (H = 7, two parts) and pool.py (radius 2) into one file of the fixed list.
Usage: python3 -I mklist.py > fixed2006.helpers.tsv.  Every row is re-checked (ticket class, Low form, budget for all t >= 0)
and both ends are recomputed."""
import sys, os, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from engine import *
F = Finder(); name = {c[1]: i for i, c in enumerate(F.cat)}
rows = {}
def add(f, d, nm, gen, h, t0, arm):
    key = (f, d); new = (h, t0, arm, gen, nm)
    if key not in rows or new[:2] < rows[key][:2]: rows[key] = new
for fn in ('shallow7_0.tsv', 'shallow7_1.tsv'):
    for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), fn)):
        if l[0] == '#': continue
        w = l.rstrip('\n').split('\t'); add(int(w[3]), int(w[4]), w[6], 1, int(w[0]), int(w[1]), w[2])
X, Y = arms(0, 0)
for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'g2.helpers.tsv')):
    if l[0] == '#': continue
    w = l.rstrip('\n').split('\t'); f, d = int(w[1]), int(w[2])
    ends = (T(f, d)[:2], T(9 * f - 1, 9 * d)[:2])
    arm = 'X' if X in ends else ('Y' if Y in ends else 'helper-end')
    if (f, d) not in rows: add(f, d, w[4], int(w[0]), 0, 0, arm)
print('# gen\tconstant\tslope\tkind\tticket\tT(f) const\tk\tT(9f-1) const\tk\tbook\tindex\tfound h\tfound t0\tadjacent to'
      '   (helper f = constant + slope*t for all t >= 0; ray 29 buyer B(t) = 5004055690642 + 2972033482752*t; ticket = receipt index in a Row314JointInterior book (kind I, Row314FloorTable.interior) or a Row314DirectSupport.Donors gate (kind R); found on the class t = t0 mod 2^h, adjacent to arm X = T(B), Y = T(9B-1), or to the far end of a first-generation helper; vertex = const + 3^k s)')
for (f, d), (h, t0, arm, gen, nm) in sorted(rows.items(), key=lambda z: (z[1][3], z[1][0], z[1][1], z[0])):
    idx = name[nm]; F.check_helper(f, d, idx, 0, 0)
    a = T(f, d)[:2]; b = T(9 * f - 1, 9 * d)[:2]
    m = re.match(r'(\w+?)\[(\d+)\]$', nm); book, i = (m.group(1), m.group(2)) if m else ('DirectSupport.Donors', nm.replace('gate', ''))
    print('%d\t%d\t%d\t%s\t%s\t%d\t%d\t%d\t%d\t%s\t%s\t%d\t%d\t%s' % (gen, f, d, F.cat[idx][0], nm, a[0], a[1], b[0], b[1], book, i, h, t0, arm))
