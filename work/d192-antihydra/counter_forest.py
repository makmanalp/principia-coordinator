"""Counter forest for the Hydra-function family: the 2-adic class forest whose leaves are the
classes n mod 2^d on which the Antihydra-rule counter (+2 even, -1 odd, start 0) hits -1 at
step d.  This is the grammar `./p affine` lacks (its desc / merge / relay grammars close no
node for H: see affine/H_*.toml).  Exact: nodes are (residue, depth), split bit-0 first;
tiling = leaves + open cylinders, Kraft sum exactly 1 at every depth.
Prints R_d (open nodes at depth d) and R_d / 2^d, the leaf count, and the depth at which a
given seed leaves the forest (None = still open: a 'thread point' at this depth).
Usage: python3 -I counter_forest.py [DEPTH] [--hydra]
"""
from __future__ import annotations

import sys
from fractions import Fraction


def main() -> None:
    depth = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 22
    hydra = "--hydra" in sys.argv  # Hydra rule: +2 at odd, -1 at even
    # node = (residue r mod 2^d, current value h_d(r), counter); children r and r + 2^d
    # h_d(r + 2^d) = h_d(r) + 3^d, so children are (h, c) and (h + 3^d, c): parity then decides.
    nodes = [(0, 0, 0)]
    kraft = Fraction(0)
    leaves_total = 0
    track = {8: None, 16: None, 3: None, -2: None, -7: None, 0: None}
    print("# depth  R_d  R_d/2^d  new leaves")
    for d in range(1, depth + 1):
        nxt = []
        new_leaves = 0
        p3 = 3 ** (d - 1)
        for r, h, c in nodes:
            for bit in (0, 1):
                rr = r + (bit << (d - 1))
                hh = h + bit * p3            # h_{d-1}(rr): value before step d
                even = (hh & 1) == 0
                up = even != hydra
                if up:
                    nxt.append((rr, hh + (hh >> 1), c + 2))
                elif c == 0:
                    new_leaves += 1
                    kraft += Fraction(1, 2**d)
                    for s in track:
                        if track[s] is None and (s - rr) % 2**d == 0:
                            track[s] = d
                else:
                    nxt.append((rr, hh + (hh >> 1), c - 1))
        nodes = nxt
        leaves_total += new_leaves
        assert kraft + Fraction(len(nodes), 2**d) == 1  # exact tiling
        if d <= 12 or d % 2 == 0:
            print(f"{d:>3} {len(nodes):>9} {len(nodes)/2**d:.6f} {new_leaves}")
    print(f"leaves {leaves_total}, open {len(nodes)} at depth {depth}; Kraft(leaves) = {float(kraft):.6f}; "
          f"limit open share 1 - (sqrt5-1)/2 = 0.381966")
    print("depth at which a seed's class becomes a halting leaf (None = open at this depth):", track)


if __name__ == "__main__":
    main()
