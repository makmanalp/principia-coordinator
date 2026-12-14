"""Direct check of the dictionary on real rays: count residues t mod 2^D on which the two normal arms of B = A + S t
merge within D steps (equal value and equal power of 3), and compare with dictionary.py's share for the buyer relation.
usage: merge_check.py A S [D=18]"""
import sys, os
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..")))
from principia.affine.forms import normal
from principia.affine.config import parse_int
A, S = parse_int(sys.argv[1]), parse_int(sys.argv[2]); D = int(sys.argv[3]) if len(sys.argv) > 3 else 18
n0, n1 = normal(A, S), normal(9 * A - 1, 9 * S)
cnt = 0
for r in range(1 << D):
    x, y, kx, ky = n0.a + 3 ** n0.k * r, n1.a + 3 ** n1.k * r, n0.k, n1.k
    for _ in range(D):
        if x & 1: x = (3 * x + 1) >> 1; kx += 1
        else: x >>= 1
        if y & 1: y = (3 * y + 1) >> 1; ky += 1
        else: y >>= 1
        if x == y and kx == ky: cnt += 1; break
print("merged residues mod 2^%d: %d  share %.6f" % (D, cnt, cnt / 2 ** D))
