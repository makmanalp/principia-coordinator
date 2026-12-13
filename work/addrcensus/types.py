#!/usr/bin/env python3
"""Address census on the open tree written by vj2 (PREFIX.open.tsv, PREFIX.paid.tsv, PREFIX.levels.tsv).
For every open class at depth d (12 <= d <= DX - GAP) and each arm, the germ addresses: the unique 2-adic point of
the class where the arm label equals P, P on an expanding integer cycle (-1; C5 = -5,-7,-10; C17 = cycle of -17).
An address is 'persistent to DX' when the class containing it at the deepest complete level DX is still open
(G0: no merge / helper path / fork; G1: G0 and not closed by the interval flag at any ancestor).
Addresses are rationals B* = a/b (Fractions); the same point seen at several depths is counted once (birth depth).
Cycle pair = (cycle where the lower arm B* ends, cycle where the upper arm 9B*-1 ends), by exact rational iteration.
Usage: python3 -I types.py PREFIX A0 S0 DX [GAP=3] [SAMPLE=0] -> PREFIX.types.tsv, PREFIX.addr.tsv
"""
import sys, random, collections
from fractions import Fraction as F
pre, A0, S0, DX = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
GAP = int(sys.argv[5]) if len(sys.argv) > 5 else 3
SAMPLE = int(sys.argv[6]) if len(sys.argv) > 6 else 0
C5 = (-5, -7, -10); C17 = (-17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34)
CYC = {0: '0', 1: 'C1', 2: 'C1', -1: '-1'}
for p in C5: CYC[p] = 'C5'
for p in C17: CYC[p] = 'C17'
GERMS = (-1,) + C5 + C17
def T(x): return x/2 if x.numerator % 2 == 0 else (3*x + 1)/2
def cyc(x, cap=20000):
    for _ in range(cap):
        if x.denominator == 1 and int(x) in CYC: return CYC[int(x)]
        x = T(x)
    return '?'
def norm(a, s):
    while s % 2 == 0:
        if a % 2: a, s = 3*a + 1, 3*s
        a //= 2; s //= 2
    return a, s
openG0 = collections.defaultdict(set); openG1 = collections.defaultdict(set)
for line in (__import__('gzip').open(pre + '.open.tsv.gz', 'rt') if __import__('os').path.exists(pre + '.open.tsv.gz') else open(pre + '.open.tsv')):
    if line.startswith('#'): continue
    p = line.split('\t'); d, r = int(p[1]), int(p[2])
    openG0[d].add(r)
    if p[5].strip() == '0': openG1[d].add(r)
random.seed(12345)
seen = {}                      # address -> (birth depth, arm, P, pair, persist G0, persist G1)
rows = []
for d in range(12, DX - GAP + 1):
    cl = sorted(openG0[d]); tot = len(cl); fac = 1.0
    if SAMPLE and tot > SAMPLE: cl = random.sample(cl, SAMPLE); fac = tot/len(cl)
    born = 0; p0 = 0; p1 = 0; pairs = collections.Counter(); pairs1 = collections.Counter()
    for r in cl:
        A, S = A0 + S0*r, S0 << d
        for arm, (a, s) in (('lo', norm(A, S)), ('hi', norm(9*A - 1, 9*S))):
            for P in GERMS:
                z = F(P - a, s)                        # class parameter of the address
                B = A + S*z
                if B in seen: continue
                born += 1
                zi = (P - a) * pow(s, -1, 1 << (DX - d)) % (1 << (DX - d))
                rr = r + (zi << d)
                g0 = rr in openG0[DX]; g1 = rr in openG1[DX]
                pair = (cyc(B), cyc(9*B - 1))
                seen[B] = (d, arm, P, pair, g0, g1)
                if g0: p0 += 1; pairs[pair] += 1
                if g1: p1 += 1; pairs1[pair] += 1
    rows.append((d, tot, len(openG1[d]), len(cl), born, p0, p1, fac, pairs, pairs1))
allpairs = sorted({k for row in rows for k in row[8]}, key=str)
with open(pre + '.types.tsv', 'w') as f:
    f.write('# depth\tR_d(G0)\tR_d(G1)\tclasses_scanned\tnew_germ_addresses\topen_at_DX_G0\topen_at_DX_G1\tscale\tdistinct_cycle_pairs_G0\t'
            + '\t'.join('%s|%s' % k for k in allpairs) + '\n')
    for d, tot, t1, n, born, p0, p1, fac, pairs, pairs1 in rows:
        f.write('%d\t%d\t%d\t%d\t%d\t%d\t%d\t%.3f\t%d\t' % (d, tot, t1, n, born, p0, p1, fac, len(pairs))
                + '\t'.join(str(pairs[k]) for k in allpairs) + '\n')
with open(pre + '.addr.tsv', 'w') as f:
    f.write('# address B* (a/b)\tbirth_depth\tarm\tcycle_point\tlower_cycle\tupper_cycle\topen_at_DX_G0\topen_at_DX_G1\n')
    for B, (d, arm, P, pair, g0, g1) in sorted(seen.items(), key=lambda kv: (kv[1][0], max(abs(kv[0].numerator), kv[0].denominator)))[:200000]:
        f.write('%d/%d\t%d\t%s\t%d\t%s\t%s\t%d\t%d\n' % (B.numerator, B.denominator, d, arm, P, pair[0], pair[1], g0, g1))
for row in rows: print(row[:8], dict(row[8]))
