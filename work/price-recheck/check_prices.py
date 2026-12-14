r"""Independent re-pricing of helper forms X + Y*s against the rebuilt catalogue (Pandoro72, audit #155).

Own code; imports nothing from principia/.  For a buyer B(s) = A + S*s and a helper c(s) = X + Y*s, the four Lean price
premises of `Ray40HelperPrice.Fit` (with the buyer replaced by B), required for EVERY s >= 0, are:
  five : c % 2304 = 2098                  <=>  X % 2304 == 2098 and Y % 2304 == 0
  nr   : not Row314OwnThreeFourFive.Raised c  (Raised b := OR over (h, P) of b % P = h, read from Lean into raised.tsv)
         <=>  for each (h, P): (h - X) % gcd(Y, P) != 0      (X + Y s = h mod P is solvable in s iff gcd | h - X;
         a solution s can always be taken >= 0, so this is exact for s >= 0)
  lt   : c < 2^30 * B                     <=>  X < 2^30 A and Y <= 2^30 S   (and X > 0, Y > 0 for 0 < c)
  floor: Floor LowDonors c, via its first disjunct LowDonors c, via
         JointInterior.Donors (book with PathData, receipt <c0, y>):  y | Y and X = c0 mod y   (then c(s) % y = c0 % y), or
         DirectSupport.Donors gate a + m t:                           m | Y, X >= a, X = a mod m (then c(s) = a + m t, t >= 0).
The Floor test is run against EVERY catalogue class (not only the receipt the package claims), and the claimed
receipt is checked separately.
usage: python3 -I check_prices.py CATALOGUE_TSV RAISED_TSV USED_TSV A S OUT_TSV"""
import sys
from math import gcd

catp, rap, usedp, A, S, outp = sys.argv[1:7]
def num(e):
    """a decimal integer, or a product of b^k factors such as 2^29*3^11."""
    v = 1
    for f in e.split("*"):
        b, _, k = f.partition("^")
        v *= int(b) ** int(k or 1)
    return v


A, S = num(A), num(S)
raised = [tuple(map(int, l.split())) for l in open(rap) if l.strip()]
inter, direct, byrec = [], [], {}
for l in open(catp):
    if l.startswith("#") or not l.strip():
        continue
    x, y, st, rec = l.rstrip("\n").split("\t")
    x, y, st = int(x), int(y), int(st)
    if rec.startswith("I:"):
        c0, yy = map(int, rec.split(":")[-2:])
        assert yy == y and c0 % y == x and st == 0
        inter.append((c0, y, rec))
    else:
        a, m = map(int, rec.split(":")[-2:])
        assert m == y and a % m == x and st == a
        direct.append((a, m, rec))
    byrec[rec] = rec


def floor_classes(X, Y):
    out = []
    for c0, y, rec in inter:
        if Y % y == 0 and (X - c0) % y == 0:
            out.append(rec)
    for a, m, rec in direct:
        if Y % m == 0 and X >= a and (X - a) % m == 0:
            out.append(rec)
    return out


stats = {}
rows = 0
with open(outp, "w") as fo:
    fo.write("# X\tY\tclaimed_receipt\tverdict\tfloor_classes_matching\n")
    for l in open(usedp):
        if l.startswith("#") or not l.strip():
            continue
        w = l.rstrip("\n").split("\t")
        X, Y, rec = int(w[0]), int(w[1]), w[5]
        rows += 1
        bad = []
        if not (X > 0 and Y > 0):
            bad.append("nonpos")
        if not (X % 2304 == 2098 and Y % 2304 == 0):
            bad.append("five")
        if any((h - X) % gcd(Y, P) == 0 for h, P in raised):
            bad.append("raised")
        if not (X < (A << 30) and Y <= (S << 30)):
            bad.append("budget")
        fc = floor_classes(X, Y)
        if not fc:
            bad.append("floor")
        if rec not in fc:
            bad.append("receipt_mismatch" if rec in byrec else "receipt_unknown")
        v = "ok" if not bad else ",".join(bad)
        stats[v] = stats.get(v, 0) + 1
        fo.write("%d\t%d\t%s\t%s\t%s\n" % (X, Y, rec, v, ";".join(fc)))
print("buyer A =", A, "S =", S, "| helpers", rows)
for k in sorted(stats):
    print("  %-30s %d" % (k, stats[k]))
