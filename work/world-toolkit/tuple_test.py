#!/usr/bin/env python3 -I
"""Multi-point ("tuple") component test: a grammar-independent lower bound on leaf depth (Dingus43, exact integers).

A leaf certificate on a cylinder C is one walk B = g_0, g_1, ..., g_m = 9B-1 of affine forms in which consecutive forms
are the two arms of a pool helper or have a common forced-step image on all of C.  At every world point t of C the same
walk is a path between cycles.  So for points t_1..t_m of C (any worlds), in the graph whose vertices are m-tuples of
cycles and whose edges are the helpers (arm tuple ~ arm tuple), the buyer's two arm tuples are joined.  Contrapositive:
if they are not joined, C is not a leaf over the pool (paper, NOTE.md).  m = 1 is the component test of comp_cert.py.

usage: tuple_test.py LEAVES POOL A S WORLDS M   (LEAVES: 'res depth' per line; points per cylinder: the first M of
        t = j/d over the worlds in turn, j = least positive residues of res*d mod 2^depth, then + 2^depth, ...)
For each leaf cylinder (must stay silent: sanity) and each parent cylinder (not a leaf in the forest): fires or not, by m."""
import sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from wt import World, read_pool, parse_int
from comp_cert import thresholds

leaves = [tuple(map(int, l.split())) for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
H = read_pool(sys.argv[2])
A, S = parse_int(sys.argv[3]), parse_int(sys.argv[4])
worlds = [int(x) for x in sys.argv[5].split(",")]
M = int(sys.argv[6])
Ws = {d: World(d) for d in worlds}
ms = [m for m in (1, 2, 3, 4, 6, 8, 12, 16, 24, 32) if m <= M]


def test(res, depth):
    pts, i = [], 0
    while len(pts) < M:
        d = worlds[i % len(worlds)]
        j = (res * d) % (1 << depth) + (i // len(worlds)) * (1 << depth)
        if j == 0:
            j = 1 << depth
        pts.append((d, j))
        i += 1
    cols = []          # per point: (a0, a1, [(l0, l1) per helper])
    for d, j in pts:
        W = Ws[d]
        nB = d * A + S * j
        row = [(W.label(nB), W.label(9 * nB - d))]
        for X, Y in H:
            n = d * X + Y * j
            row.append((W.label(n), W.label(9 * n - d)))
        cols.append(row)
    out = []
    for m in ms:
        a0 = tuple(cols[q][0][0] for q in range(m))
        a1 = tuple(cols[q][0][1] for q in range(m))
        if a0 == a1:
            out.append(0)
            continue
        edges = [(tuple(cols[q][h][0] for q in range(m)), tuple(cols[q][h][1] for q in range(m))) for h in range(1, len(H) + 1)]
        kf, kc = thresholds(edges, a0, a1)
        out.append(1 if kc > len(H) else 0)
    return out


parents = sorted({(r % (1 << (D - 1)), D - 1) for r, D in leaves if D > 0} - set(leaves))
print("# %d leaves, %d parent cylinders, pool %d, worlds %s, m = %s" % (len(leaves), len(parents), len(H), worlds, ms))
for name, cyls in (("leaf", leaves), ("parent", parents)):
    tot = [0] * len(ms)
    bydepth = {}
    for r, D in cyls:
        o = test(r, D)
        tot = [x + y for x, y in zip(tot, o)]
        bd = bydepth.setdefault(D, [0, 0])
        bd[0] += 1
        bd[1] += o[-1]
    print("%s cylinders: %d; fires by m: %s" % (name, len(cyls), "  ".join("m=%d:%d" % (m, x) for m, x in zip(ms, tot))))
    print("   by depth (cylinders, fires at m=%d): %s" % (ms[-1], "  ".join("%d:(%d,%d)" % (D, v[0], v[1]) for D, v in sorted(bydepth.items()))))
    if name == "leaf" and any(tot):
        print("   VIOLATION: a leaf cylinder was certified as not a leaf")
    sys.stdout.flush()
