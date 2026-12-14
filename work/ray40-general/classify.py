"""Classify helpers f = X + Y t of a ray B = A + S t by the thread point they aim at.
For each root arm N_i(t) = a_i + 3^k_i t (normal forms of B and 9B-1) the helper is f = lam (N_i - c*) with
lam = Y / 3^k_i and c* = a_i - 3^k_i X / Y.  'Aimed at centre ctr of arm i' means delta = f(t0) = X - Y (a_i - ctr)/3^k_i
is small, t0 = (ctr - a_i)/3^k_i.   usage: classify.py A S HELPERS_TSV(col a,s at 2,3 | pool X Y at 0,1) [--pool]"""
import sys, os
from fractions import Fraction as Fr
from collections import Counter
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..")))
from principia.affine.forms import normal
from principia.affine.config import parse_int
A, S = parse_int(sys.argv[1]), parse_int(sys.argv[2])
pool = "--pool" in sys.argv
H = []
for l in open(sys.argv[3]):
    w = l.rstrip("\n").split("\t")
    if not w[0].isdigit(): continue
    if pool: H.append(("?", int(w[0]), int(w[1])))
    else: H.append((w[1], int(w[2]), int(w[3])))
arms = [normal(A, S), normal(9 * A - 1, 9 * S)]
print("arms", [(n.a, n.k, n.clock) for n in arms])
CYC = [0, 1, 2, -1, -5, -7, -10, -17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34]
def v(n, p):
    k = 0
    while n % p == 0: n //= p; k += 1
    return k
rows = []
best = Counter(); lam = Counter(); dbits = Counter()
for kind, X, Y in H:
    e2, e3 = v(Y, 2), v(Y, 3)
    cand = []
    for i, n in enumerate(arms):
        for c in CYC:
            d = Fr(X) - Fr(Y * (n.a - c), 3 ** n.k)
            cand.append((abs(d), i, c, d))
    ad, i, c, d = min(cand)
    lb = (abs(d.numerator) // d.denominator).bit_length()
    rows.append((kind, X, Y, e2 - v(S, 2), e3 - v(S, 3), i, c, d, lb))
    best[(i, c)] += 1; lam[(e2 - v(S, 2), e3 - v(S, 3))] += 1; dbits[lb // 4 * 4] += 1
print("n", len(rows))
print("best (arm, centre):", sorted(best.items(), key=lambda x: -x[1]))
print("|delta| bits (bucket 4):", sorted(dbits.items()))
print("log2 Y range", min(r[2] for r in rows).bit_length(), max(r[2] for r in rows).bit_length())
ex = Counter(r[3] for r in rows); print("x = v2(Y)-v2(S):", sorted(ex.items()))
ey = Counter(r[4] for r in rows); print("y = v3(Y)-v3(S):", sorted(ey.items()))
bk = Counter((r[0], r[5], r[6]) for r in rows); print("kind/arm/centre:", sorted(bk.items(), key=lambda x: -x[1])[:30])
with open(sys.argv[4] if len(sys.argv) > 4 and not sys.argv[4].startswith("--") else "/dev/null", "w") as f:
    f.write("kind\tX\tY\tx\ty\tarm\tcentre\tdelta\tdelta_bits\n")
    for r in rows:
        f.write("\t".join(map(str, r)) + "\n")
