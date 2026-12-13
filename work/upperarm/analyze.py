#!/usr/bin/env python3
"""Tables from probe.py output.  Usage: python3 -I analyze.py contacts.tsv classes.tsv"""
import sys, collections
fc, fk = sys.argv[1], sys.argv[2]
cls = [l.rstrip('\n').split('\t') for l in open(fk) if not l.startswith('#')]
con = [l.rstrip('\n').split('\t') for l in open(fc) if not l.startswith('#')]
grp = lambda st: 'open' if st == 'open' else 'closed'

print('## T1 contact frequency per class: share with >=1 contact at L1 (up) / L0 (low), mean counts')
print('row\tdepth\tgroup\tn\tup>0\tlow>0\tmean_up\tmean_low')
agg = collections.defaultdict(list)
for c in cls:
    agg[c[0], int(c[1]), grp(c[3])].append((int(c[6]), int(c[7])))
for k in sorted(agg):
    v = agg[k]; n = len(v)
    print('%s\t%d\t%s\t%d\t%.3f\t%.3f\t%.2f\t%.2f' % (k[0], k[1], k[2], n, sum(1 for u, l in v if u) / n,
          sum(1 for u, l in v if l) / n, sum(u for u, l in v) / n, sum(l for u, l in v) / n))

print('\n## T2 contacts by arm, branch, profile (all rows/depths), open vs closed classes')
t = collections.Counter()
for c in con: t[grp(c[3]), c[4], c[5], c[10]] += 1
for k in sorted(t): print('\t'.join(k), t[k], sep='\t')

print('\n## T3 3-exponent b of the helper slope c1 = 2^a 3^b, by arm and branch')
def v3(x):
    k = 0
    while x % 3 == 0: x //= 3; k += 1
    return k
t = collections.Counter()
for c in con:
    t[c[4], c[5], int(c[9])] += 1
for k in sorted(t): print(k[0], k[1], 'b=%d' % k[2], t[k], sep='\t')

print('\n## T4 meet step relative to the arm length (K - meet), by arm and branch')
t = collections.Counter()
for c in con:
    if c[12] != 'None': t[c[4], c[5], int(c[13]) - int(c[12])] += 1
for k in sorted(t): print(k[0], k[1], 'K-meet=%d' % k[2], t[k], sep='\t')

print('\n## T5 other end of the contact edge')
t = collections.Counter((c[4], c[5], c[14]) for c in con)
for k in sorted(t): print('\t'.join(k), t[k], sep='\t')

print('\n## T6 centring (n-4ce0013262 sense, |delta|<=1/2 on the contacted arm)')
t = collections.Counter()
for c in con:
    cent = c[17] if c[4] == 'up' else c[20]
    t[c[4], cent] += 1
for k in sorted(t): print('\t'.join(k), t[k], sep='\t')
mx = max((abs(float(c[15])) if c[4] == 'up' else abs(float(c[18]))) for c in con) if con else 0
print('max |delta| on contacted arm: %.4f' % mx)

print('\n## T7 closed classes: last hop of the paid path (upper end), profile and slope')
t = collections.Counter((c[13], c[14]) for c in cls if c[10] == 'paid')
for k, n in t.most_common(15): print(k[0], k[1], n, sep='\t')
st = collections.Counter((c[3], c[10]) for c in cls if c[3] != 'open')
print('census vs re-solve:', dict(st))
