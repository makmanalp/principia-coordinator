#!/usr/bin/env python3
"""Tables for NOTE.md: open shares per depth for the three states, three leaf modes, worlds 1 and 5."""
import sys
from chainrel import forest
K = int(sys.argv[1]) if len(sys.argv) > 1 else 18
STATES = [(1, -1), (1, -2), (1, -4)]
def line(tag, rows, ks):
    d = {k: (n, m, s, o) for k, n, m, s, o in rows}
    return tag + "\t" + "\t".join(f"{d[k][1]:.4f}/{d[k][2]:.4f}/{d[k][3]:.4f}" for k in ks)
ks = [k for k in (4, 8, 12, 16, 18, 20, 22) if k <= K]
print("merged/smaller/open share at k =", ks)
for d, sc in ((1, 1), (5, 1), (5, 5)):
    for (D, g) in STATES:
        g2 = g * sc
        for mode, C in (('merge', ()), ('self', ()), ('fam', (-1 * sc, 1 * sc, -3 * sc, 3 * sc))):
            try: rows, leaves, level = forest(D, g2, K, d, mode, C)
            except SystemExit: print(f"3x+{d} ({D},{g2}) {mode}\tn/a (state not on a thread of C in this world)"); continue
            print(line(f"3x+{d} ({D},{g2}) {mode}", rows, ks))
