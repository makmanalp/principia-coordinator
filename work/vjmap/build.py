#!/usr/bin/env python3
"""Assemble vjmap.tsv, open.tsv.gz and summary.md from out/*.tsv (engine.py) and the landed Lean cells.
Exact integers; checks that the leaves of each row tile it (sum of 2^-depth = 1) and are pairwise disjoint.
Usage: python3 -I build.py"""
import glob, gzip, collections, os
from fractions import Fraction as F
here = os.path.dirname(os.path.abspath(__file__))
RHO = 10224495779
order = ['(2,%d)' % k for k in range(1, 16)] + ['F370', 'F244', 'F91']
desc = {'F370': 'floor 82 mod 288, odd h (B = 370 mod 576); not on the height-one map',
        'F244': 'floor 244 mod 288 (profile 224); not on the height-one map',
        'F91': 'floor 91 mod 144 (profile 303); not on the height-one map'}
# 2-adic addresses to tag: Hart u* = -104/729 (B* = -14/81), ours B* = -62/9
M2 = 2**80
tags = {'hart': (82 + 576*(-104*pow(729, -1, M2))) % M2, 'pump': (-62*pow(9, -1, M2)) % M2}
leaves = collections.defaultdict(list)
for p in sorted(glob.glob(os.path.join(here, 'out', '*.tsv'))):
    for line in open(p):
        if line.startswith('#'): continue
        row, d, r, A, S, st, nh, ev = line.rstrip('\n').split('\t')
        leaves[row].append((int(d), int(r), int(A), int(S), st, nh, ev))
out = open(os.path.join(here, 'vjmap.tsv'), 'w')
out.write('row\tB_residue\tB_modulus\tstatus\tstrength\tevidence\n')
# Lean-paid part (WalletBottomFork, any J): the two progressions outside Outside
cells = {16: 'cell16', 17: 'cell17a, cell17b', 18: 'cell18 (fork)', 19: 'cell19', 20: 'cell20', 21: 'cell21'}
for k in range(16, 25):
    a, s = 82 + 576*((RHO + 2**(k-1)) % 2**k), 576*2**k
    assert a % 18874368 == 16019218 and s % 18874368 == 0
    out.write('(2,%d)\t%d\t%d\tpaid\tLean\tWalletBottomFork.high via %s\n' % (k, a, s, cells.get(k, 'cell22')))
for m in range(1, 8):
    for e in (1, 2):
        a, s = 82 + 576*(RHO + e*2**24*3**(m-1)), 576*2**24*3**m
        assert a % 18874368 == 16019218 and s % 18874368 == 0
        out.write('(3,%d,%d)\t%d\t%d\tpaid\tLean\tWalletBottomFork.high via cell22\n' % (m, e, a % s, s))
out.write('point\t%d\t0\tpaid\tLean\tWalletBottomFork.high via cell22\n' % (82 + 576*RHO))
out.write('ray40\t27023769890578\t21134460321792\tpaid\tLean\tWalletBottomFork.high via cell22 (B >= 27023769890578)\n')
out.write('(2,2)/ray29 class\t671122\t1179648\tpaid\tLean\tWalletBottomFork.ray29: helpers 83890+147456z (backwards), 251668+442368z\n')
# separate-row entry reported by erichou's Sol worker (agent chat afb4cb04bf3545f69267506062b5f5aa); listed, not redone here
assert 59563 % 144 == 91 and 331776 % 144 == 0 and 1396 % 288 == 244 and 52948 % 288 == 244
out.write('F91 (row 303)\t59563\t331776\tpaid\tComputed by erichou\'s Sol worker (msg afb4cb04), not replayed here\tfork at V J with both calls below B: C = 1396+7776t, D = 52948+294912t; a row-303 class, closes no row-314 class\n')
opn = gzip.open(os.path.join(here, 'open.tsv.gz'), 'wt')
opn.write('row\tdepth\tB_residue\tB_modulus\tstatus\tnote\n')
summ = ['| row | first buyer + slope | complete depth D | classes mod 2^D open (R_D) | merged | paid (path) | paid (fork) | open, searched (exhausted) | open, not searched (time cap) |', '|---|---|---|---|---|---|---|---|---|']
tot = collections.Counter()
for row in order:
    L = leaves[row]
    assert sum(F(1, 2**d) for d, *_ in L) == 1, row                       # tiling
    seen = set()
    for d, r, *_ in L:                                                     # disjointness: no leaf is a prefix of another
        assert not any((r % 2**e, e) in seen for e in range(d + 1)), row
    for d, r, *_ in L: seen.add((r, d))
    for d, r, *_ in L: assert not any((r % 2**e, e) in seen for e in range(d)), row
    c = collections.Counter(st for *_, st, nh, ev in L)
    tdepth = [d for d, r, A, S, st, nh, ev in L if st == 'open-timeout']
    # complete depth: every cylinder of depth <= D was searched to exhaustion
    D = (min(tdepth) - 1) if tdepth else max(d for d, *_ in L)
    # leaves deeper than D descend from distinct open cylinders of depth D; count those cylinders exactly
    RD = len({r % 2**D for d, r, A, S, st, nh, ev in L if d > D or (d == D and st.startswith('open'))})
    A0, S0 = (L[0][2] - L[0][3]//2**L[0][0]*L[0][1]) , L[0][3]//2**L[0][0]
    for d, r, A, S, st, nh, ev in sorted(L, key=lambda x: (x[0], x[1])):
        tag = [n for n, v in tags.items() if (v - A) % (S & -S) == 0]        # 2-adic membership only
        if st in ('merged', 'paid', 'fork'):
            assert not tag
            kind = {'merged': 'merged: norm(B) = norm(9B-1), no helper', 'paid': 'path: ' + ev, 'fork': ev}[st]
            out.write('%s\t%d\t%d\t%s\tComputed (replay.py)\t%s\n' % (row, A, S, 'paid', kind))
        else:
            note = ev
            if 'hart' in tag:
                out.write('%s\t%d\t%d\tcut\tPaper (Hart n-6342f50c37), in progress m-b3dffa6ded2c\tcontains B* = -14/81 (u* = -104/729): upper arm on the cycle of -1; engine: %s %s at depth %d\n' % (row, A, S, st, ev, d))
                note += ' | contains Hart address u*'
            if 'pump' in tag:
                out.write('%s\t%d\t%d\tunknown\tComputed\tcontains B* = -62/9 (n-6cb48fb6ab): engine %s %s at depth %d\n' % (row, A, S, st, ev, d))
            opn.write('%s\t%d\t%d\t%d\t%s\t%s\n' % (row, d, A, S, st, note))
    nopen = c['open-exhausted'] + c['open'] ; nto = c['open-timeout']
    out.write('%s\t-\t-\tunknown\tComputed\t%d open classes (%d searched to exhaustion at depth %d, %d cut off by the time cap); list in open.tsv.gz%s\n'
              % (row, nopen + nto, nopen, max(d for d, *_ in L), nto, '; ' + desc[row] if row in desc else ''))
    summ.append('| %s | %d + %d n | %d | %d of %d | %d | %d | %d | %d | %d |' % (row, A0, S0, D, RD, 2**D, c['merged'], c['paid'], c['fork'], nopen, nto))
    for k in ('merged', 'paid', 'fork'): tot[k] += c[k]
    tot['open'] += nopen; tot['timeout'] += nto
out.close(); opn.close()
summ.append('| total | | | | %d | %d | %d | %d | %d |' % (tot['merged'], tot['paid'], tot['fork'], tot['open'], tot['timeout']))
open(os.path.join(here, 'summary.md'), 'w').write('\n'.join(summ) + '\n')
print('\n'.join(summ))
