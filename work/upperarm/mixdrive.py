#!/usr/bin/env python3
"""Mixed-radix refinement of census-open classes, via vjmix (C).  For each class of IN (row A0 S0 depth res ...)
and each radix R in {3^k, k<=KMAX} u {2^t, t<=TMAX} the class is split into R sub-classes z = rho + R z'; each
is solved by vjmix (complete Bottom-helper grammar of the V J map at slope 9*2^e*3^k).
Output per (class, radix): sub-classes, with upper contact (nnb_up>0), with lower contact, closed, statuses.
Usage: python3 -I mixdrive.py IN.tsv OUT.tsv KMAX TMAX [M]"""
import sys, subprocess, os
fin, fout, KMAX, TMAX = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
M = sys.argv[5] if len(sys.argv) > 5 else '150'
exe = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'vjmix')
jobs = []
for line in open(fin):
    if line.startswith('#') or not line.strip(): continue
    row, A0, S0, d, r = line.split()[:5]; A0, S0, d, r = int(A0), int(S0), int(d), int(r)
    e00 = (S0 // 9).bit_length() - 1; assert 9 << e00 == S0
    A, S = A0 + S0*r, S0 << d
    rads = [('3^%d' % k, 3**k, 0, k) for k in range(0, KMAX + 1)] + [('2^%d' % t, 2**t, t, 0) for t in range(1, TMAX + 1)]
    for nm, R, t, k in rads:
        for rho in range(R): jobs.append((row, d, r, nm, R, A + S*rho, e00 + d + t, k))
inp = ''.join('%d %d %d\n' % (j[5], j[6], j[7]) for j in jobs)
res = subprocess.run([exe, M], input=inp, capture_output=True, text=True, check=True).stdout.splitlines()
assert len(res) == len(jobs)
agg = {}
for j, l in zip(jobs, res):
    f = l.split('\t'); key = j[:5]
    a = agg.setdefault(key, [0, 0, 0, set()])
    a[0] += int(f[6]) > 0; a[1] += int(f[5]) > 0; a[2] += not f[3].startswith('open'); a[3].add(f[3])
with open(fout, 'w') as o:
    o.write('# row\tdepth\tres\tradix\tsubclasses\tsub_up>0\tsub_low>0\tsub_closed\tall_closed\tstatuses\n')
    for key, a in agg.items():
        o.write('%s\t%d\t%d\t%s\t%d\t%d\t%d\t%d\t%d\t%s\n' % (key + (a[0], a[1], a[2], int(a[2] == key[4]), ','.join(sorted(a[3])))))
