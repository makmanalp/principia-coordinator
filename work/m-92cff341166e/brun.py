"""B-run blocks w = A^a B^r (center -1): any slope p = m/2^e < 1 with a replacement?  Also mixed blocks
A^a (B^s A^c)^j B.  Exact; prints every success with p < 1."""
from __future__ import annotations

import sys
from fractions import Fraction as Fr

from verify import inv, reach  # same folder

def blocks(amax: int, rmax: int):
    for a in range(0, amax + 1):
        for r in range(1, rmax + 1):
            yield f"A^{a}B^{r}", "1" * a + "10" * r
    for a in range(0, amax + 1, 3):
        for s in range(1, 6):
            for c in range(1, 4):
                for j in range(1, 5):
                    yield f"A^{a}(B^{s}A^{c})^{j}B", "1" * a + ("10" * s + "1" * c) * j + "10"

def main() -> None:
    amax, rmax = int(sys.argv[1]), int(sys.argv[2])
    n = hits = 0
    for name, w in blocks(amax, rmax):
        eta = -1 - inv(w, Fr(-1))
        lead = len(w) - len(w.lstrip("1"))
        for e in range(1, lead + 1):
            for m in range(2 ** (e - 1) + 1, 2**e, 2):
                p = Fr(m, 2**e)
                n += 1
                U = reach(-1 - p * eta, cap=20000)
                if U is not None:
                    hits += 1
                    print("HIT", name, p, len(U), U.count("1"), w.count("1"))
    print("pairs tested", n, "hits", hits)

if __name__ == "__main__":
    main()
