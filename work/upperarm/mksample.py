#!/usr/bin/env python3
"""Input list for probe.py: every closed class (paid/fork/merged) at depths 13-17 of the census
(work/addrcensus/res/r2k.paid.tsv.gz) and a uniform sample of NOPEN open classes per row and depth 13-20
(fixed seed).  Usage: python3 -I mksample.py NOPEN > sample.tsv"""
import sys, gzip, random, collections
ROWS = {'21': ('(2,1)', 82, 1152), '22': ('(2,2)', 658, 2304), '23': ('(2,3)', 4114, 4608), '24': ('(2,4)', 6418, 9216)}
NOPEN = int(sys.argv[1]); rnd = random.Random(121)
base = '../addrcensus/res/r%s.%s.tsv.gz'
print('# row\tA0\tS0\tdepth\tres\tstatus')
for k, (nm, A0, S0) in ROWS.items():
    for L in gzip.open(base % (k, 'paid'), 'rt'):
        if L[0] == '#': continue
        f = L.split('\t'); d = int(f[1])
        if 13 <= d <= 17: print('%s\t%d\t%d\t%d\t%s\t%s' % (nm.replace(' ', ''), A0, S0, d, f[2], f[3].strip()))
    byd = collections.defaultdict(list)
    for L in gzip.open(base % (k, 'open'), 'rt'):
        if L[0] == '#': continue
        f = L.split('\t'); d = int(f[1])
        if 13 <= d <= 20: byd[d].append(f[2])
    for d in sorted(byd):
        for r in rnd.sample(byd[d], min(NOPEN, len(byd[d]))):
            print('%s\t%d\t%d\t%d\t%s\topen' % (nm, A0, S0, d, r))
