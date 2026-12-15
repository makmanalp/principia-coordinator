# shares.py -- Dingus117. Reads work/sharp-threshold/pair.c output; prints, per k, the share of each
# ordered pair of distinct labels among the strict survivors (pair.c column Eminus = gap <= -1 through k,
# the same set as anton's 1 + J_i(Y) - J_i(X) > 0), next to the product of the label densities.
import sys, re
cur = None
def flush(c):
    if not c: return
    n = c['n']; labs = sorted({a for a, _ in c['tab']})
    rho = {a: (sum(v[0] for (x, y), v in c['tab'].items() if x == a) + sum(v[0] for (x, y), v in c['tab'].items() if y == a)) / (2 * n) for a in labs}
    out = ["k=%d strict=%d (%.4f of octave)" % (c['k'], c['nEm'], c['nEm'] / n)]
    for a in labs:
        for b in labs:
            if a != b:
                v = c['tab'].get((a, b), (0, 0, 0))
                out.append("(%d,%d) %d %.4f [%.4f]" % (a, b, v[2], v[2] / c['nEm'], rho[a] * rho[b]))
    print("  ".join(out))
for line in open(sys.argv[1]):
    if line.startswith('world'):
        flush(cur)
        g = re.search(r'k=(\d+) (\w+) n=(\d+)\s+noBalMerge=(\d+).*hneg=(\d+)', line)
        cur = dict(k=int(g.group(1)), n=int(g.group(3)), nEm=int(g.group(5)), tab={})
    elif line.startswith('  P='):
        g = re.match(r'\s+P=(-?\d+) Q=(-?\d+)\s+all=(\d+)\s+E=(\d+)\s+Eminus=(\d+)', line)
        cur['tab'][(int(g.group(1)), int(g.group(2)))] = (int(g.group(3)), int(g.group(4)), int(g.group(5)))
flush(cur)
