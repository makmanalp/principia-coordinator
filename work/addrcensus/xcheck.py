# cross-check vj2 (C, 64-bit) against work/vjmap/engine.py (Python, independent code) on a random sample of deep classes
import sys, random
sys.path.insert(0, '../vjmap'); import engine as E
random.seed(7); rows = {'r21': (82, 1152), 'r22': (658, 2304), 'r23': (4114, 4608)}
tot = bad = 0
for tag, (A0, S0) in rows.items():
    lines = [l.split('\t') for fn in ('.open.tsv', '.paid.tsv') for l in open('res/' + tag + fn) if not l.startswith('#')]
    deep = [p for p in lines if 14 <= int(p[1]) <= 15]; closed = [p for p in deep if not p[3].startswith('open')]
    for p in random.sample(deep, 25) + random.sample(closed, 15):
        d, r = int(p[1]), int(p[2]); st = E.solve(A0 + S0*r, S0 << d, 150)[0]; tot += 1
        if st != p[3].strip(): bad += 1; print('MISMATCH', tag, d, r, st, p[3])
print('cross-check classes', tot, 'mismatches', bad)
