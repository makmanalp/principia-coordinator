#!/usr/bin/env python3
"""merge.py -- Pandoro56, backlog #123.  Test simple parity-word predictors of closure in the depth follow.
For each followed integer B (row (2,k)), K(d) = 6 + k + d forced steps at census depth d.
Word quantities (exact integers):
  fdU  = first i with 9 * 3^{o_i(9B-1)} <= 2^i   (upper arm formally dropped by 9: T^i(9B-1) as a form has slope <= S)
  fdB  = first i with 3^{o_i(B)} <= 2^i          (lower arm formally dropped by 1)
  idU  = first i with T^i(9B-1) < B              (integer drop of the upper arm below B)
For every depth solved: was the upper component larger than {L1}?  First depth with an upper contact, first closed depth.
Prints the cross-tables used in the note.  Usage: python3 -I merge.py FOLLOW_OUT.tsv [...]"""
import sys, collections

ROWK = {'(2,1)': 1, '(2,2)': 2, '(2,3)': 3, '(2,4)': 4}
def T(x): return (3*x + 1)//2 if x & 1 else x//2
def fd(x, mult, n=2000):
    o = 0
    for i in range(n):
        if mult * 3**o <= 2**i and i > 0: return i
        if x & 1: o += 1
        x = T(x)
    return -1
def idrop(x, B, n=5000):
    for i in range(n):
        if x < B: return i
        x = T(x)
    return -1

per = collections.OrderedDict()
for fn in sys.argv[1:]:
    for l in open(fn):
        if l.startswith('#'): continue
        r = l.rstrip('\n').split('\t')
        if r[4] == 'timecap': continue
        p = per.setdefault((r[0], int(r[2])), {'row': r[1], 'rows': []})
        p['rows'].append(r)
tab = collections.Counter(); gaps = collections.Counter(); gapc = collections.Counter(); first_up = []
viol = []
for (tag, B), p in per.items():
    k = ROWK[p['row']]; U = 9*B - 1
    fdU, fdB, idU = fd(U, 9), fd(B, 1), idrop(U, B)
    up_d = None; close = None
    for r in p['rows']:
        d = int(r[3]); K = 6 + k + d
        if r[4] in ('paid', 'fork', 'merged'): close = (K, r[4]); break
        if r[4] in ('open', 'opencap') and int(r[6]) > 1 and up_d is None: up_d = K
    Klast = 6 + k + int(p['rows'][-1][3])
    if up_d is not None: gaps[min(max(up_d - fdU, -5), 15)] += 1
    if close: gapc[(close[1], min(max(close[0] - fdU, -5), 30))] += 1
    reached = Klast >= fdU
    tab[('upper dropped formally within reach' if reached else 'not dropped within reach', 'closed' if close else 'open')] += 1
    if close and close[0] < fdU: viol.append((tag, B, close, fdU))
print('integers', len(per))
for k2, v in sorted(tab.items()): print(k2, v)
print('first upper contact K minus fdU (histogram, clipped):', sorted(gaps.items()))
print('closure K minus fdU by status:', sorted(gapc.items()))
print('closures before the upper arm formally dropped by 9:', len(viol), viol[:10])
