"""Is each helper the nearest class member to lam*(arm - centre)?  Uses the shipped catalogue snapshot (Interior/Direct).
usage: nearest.py A S classified.tsv"""
import sys, os
from fractions import Fraction as Fr
from math import gcd
from collections import Counter
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..")))
from principia.affine import pools
from principia.affine.forms import normal
from principia.affine.config import parse_int
A, S = parse_int(sys.argv[1]), parse_int(sys.argv[2])
cat = pools.load_catalogue()
bymod = {}
for (x, y, st) in cat: bymod.setdefault(y, {})[x] = st
arms = [normal(A, S), normal(9 * A - 1, 9 * S)]
CYC = [0, 1, 2, -1, -5, -7, -10, -17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34]
res = Counter(); ratio = Counter(); nocls = 0; ctrs = Counter()
for l in open(sys.argv[3]):
    w = l.split("\t")
    if w[0] == "kind": continue
    kind, X, Y = w[0], int(w[1]), int(w[2])
    Ms = [y for y, d in bymod.items() if Y % y == 0 and X % y in d and X >= d[X % y]]
    if not Ms:
        nocls += 1; res[(kind, "no-class")] += 1; continue
    M = min(y * 2304 // gcd(y, 2304) for y in Ms)
    best = min((abs(Fr(X) - Fr(Y * (n.a - c), 3 ** n.k)), i, c) for i, n in enumerate(arms) for c in CYC)
    r = best[0] / M
    tag = "<1" if r < 1 else "<2" if r < 2 else "<16" if r < 16 else ">=16"
    res[(kind, tag)] += 1
    if r < 2: ctrs[(best[1], best[2])] += 1
print(sorted(res.items())); print("centres among nearest (<2M):", sorted(ctrs.items(), key=lambda x: -x[1]))
