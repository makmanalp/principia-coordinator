"""Negative control for the sign in T (n-f892b33831 replay details): with +d_B in
place of -d_B the actual word v gets weight L_A(z_A(u) + 2 d_B(v)), which can be 0,
so the 'code' is not a code.  Counts such superset pairs (A=B=5) and prints one witness.
usage: python3 -I signwitness.py W5.bin"""
from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cert402 as c  # noqa: E402

G = 243


def main() -> None:
    D = c.load(sys.argv[1])
    L = c.weights(D)
    inv = pow(2, -D["t"], G)
    zs = sorted({(inv * c3 % G, inv * c7 % G) for c3, c7, _ in D["fibers"]})
    ds = sorted({(e // G, e % G) for _, _, dl in D["fibers"] for e in dl})
    bad = tot = 0
    wit = None
    for z3, z7 in zs:
        for d3, d7 in ds:
            tot += 1
            ok_minus = L[((z3) % G) * G + (z7) % G] > 0  # y - d = z: always occupied
            w_plus = L[((z3 + 2 * d3) % G) * G + (z7 + 2 * d7) % G]
            assert ok_minus
            if w_plus == 0:
                bad += 1
                wit = wit or ((z3, z7), (d3, d7))
    print(f"(z, d mod 243) combinations: {tot}; actual word weight 0 under +d: {bad}; witness z,d = {wit}")


if __name__ == "__main__":
    main()
