#!/usr/bin/env python3
"""droptest.py -- Pandoro56, #123.  For census classes (work/upperarm/sample.tsv: closed classes depth 13-17 and open
samples 13-20), test whether the upper arm has formally dropped by 9 within the K forced steps of the class:
exists i <= K with 9*3^{o_i(9A-1)} <= 2^i (the form T^i(9B-1) has slope <= S).  Also the lower arm by 1 (3^{o_i(A)} <= 2^i
is automatic at i=1 here) and by 9 (9*3^{o_i(A)} <= 2^i).  The parity word of the first K steps is common to the class.
Usage: python3 -I droptest.py ../upperarm/sample.tsv"""
import sys, collections
def T(x): return (3*x+1)//2 if x & 1 else x//2
def fd(x, mult, K):
    o = 0
    for i in range(1, K+1):
        if x & 1: o += 1
        x = T(x)
        if mult*3**o <= 2**i: return i
    return -1
tab = collections.Counter(); lag = collections.defaultdict(collections.Counter)
for l in open(sys.argv[1]):
    if l.startswith('#'): continue
    row, A0, S0, d, res, st = l.rstrip('\n').split('\t')
    A0, S0, d, res = int(A0), int(S0), int(d), int(res)
    e = (S0 & -S0).bit_length() - 1; K = e + d; A = A0 + S0*res
    u = fd(9*A-1, 9, K); w = fd(A, 9, K)
    tab[(st, 'U dropped by 9' if u > 0 else 'U not dropped', 'B dropped by 9' if w > 0 else 'B not')] += 1
    if u > 0: lag[st][min(K-u, 12)] += 1
for k, v in sorted(tab.items()): print(k, v)
for st, c in lag.items(): print(st, 'K - first drop:', sorted(c.items()))
