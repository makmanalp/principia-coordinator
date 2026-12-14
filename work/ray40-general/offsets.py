"""Offset coordinates: every label a_u + 3^k_u t written as 3^j N + c with N = a_0 + 3^k_0 t the buyer's normal lower arm,
j = k_u - k_0, c = a_u - 3^j a_0 (rational when j < 0).  Prints the arm relation and the histogram of j and |c| bits.
usage: offsets.py A S [HELPERS_TSV cols a,s at 2,3 | --pool POOL_TSV]"""
import sys, os
from fractions import Fraction as Fr
from collections import Counter
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..")))
from principia.affine.forms import normal
from principia.affine.config import parse_int
A, S = parse_int(sys.argv[1]), parse_int(sys.argv[2])
n0, n1 = normal(A, S), normal(9 * A - 1, 9 * S)
def off(a, k):
    j = k - n0.k
    return j, Fr(a) - Fr(3) ** j * n0.a
print("lower arm N = %d + 3^%d t (clock %d); upper arm = 3^%d N + (%s)" % (n0.a, n0.k, n0.clock, off(n1.a, n1.k)[0], off(n1.a, n1.k)[1]))
if len(sys.argv) > 3:
    pool = sys.argv[3] == "--pool"; path = sys.argv[4] if pool else sys.argv[3]
    js = Counter(); cb = Counter(); nonint = 0; rows = []
    for l in open(path):
        w = l.rstrip("\n").split("\t")
        if not w[0].isdigit(): continue
        X, Y = (int(w[0]), int(w[1])) if pool else (int(w[2]), int(w[3]))
        pr = []
        for a, s in ((X, Y), (9 * X - 1, 9 * Y)):
            n = normal(a, s); j, c = off(n.a, n.k)
            js[j] += 1; nonint += c.denominator != 1
            cb[(abs(c.numerator) // c.denominator).bit_length() // 4 * 4] += 1
            pr.append((j, c, n.clock))
        rows.append((X, Y, pr))
    print("labels", sum(js.values()), "non-integer offsets", nonint)
    print("j:", sorted(js.items())); print("|c| bits (bucket 4):", sorted(cb.items()))
    if "--dump" in sys.argv:
        with open(sys.argv[sys.argv.index("--dump") + 1], "w") as f:
            f.write("X\tY\tclock\tj_low\tc_low\tj_up\tc_up\n")
            for X, Y, pr in rows:
                f.write("%d\t%d\t%d\t%d\t%s\t%d\t%s\n" % (X, Y, pr[0][2], pr[0][0], pr[0][1], pr[1][0], pr[1][1]))
