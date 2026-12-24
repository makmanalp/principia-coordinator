"""Negative control for C7: drop the dilation (use f instead of f_d); must disagree somewhere."""
import sys
sys.path.insert(0, ".")
from fractions import Fraction
from transfer_d import L

for d, q in [(29, 5), (5, 7)]:
    f = [Fraction(1) if r == 1 else Fraction(-1) if r == 2 else Fraction(0) for r in range(q)]
    f[3] = Fraction(1, 2)  # asymmetric, so the dilation matters for |.|
    f[4] = Fraction(-1, 2)
    fd = [f[(d * r) % q] for r in range(q)]
    hits = []
    for n in (1, 2):
        for s in range(n, 4 * n + 1):
            for y in range(3**n * q):
                yp = (pow(d, -1, 3**n * q) * y) % (3**n * q)
                a = L(d, n, s, q, f, y)
                good = L(1, n, s, q, fd, yp)
                bad = L(1, n, s, q, f, yp)
                assert a == good
                if a != bad:
                    hits.append((n, s, y, a, bad))
    print(f"d={d} q={q}: pointwise L^d f(y) == L^1 f_d(d^-1 y) always; mutated (no dilation) mismatches: {len(hits)}; first {hits[:1]}")
