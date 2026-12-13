"""Checkpoint counts of n-4801978cfc from a leaf list ('residue depth' per line), and the open nodes below a checkpoint.
Usage: python3 -I tails.py LEAVES CDEPTH CRESIDUE [NLEAVES]"""
import sys, collections
cd, cr = int(sys.argv[2]), int(sys.argv[3])
below = []; grid = {}; n = 0; mass = 0; dmax = 0
for line in open(sys.argv[1]):
    r, d = map(int, line.split()); n += 1; dmax = max(dmax, d)
    if d > cd and r % (1 << cd) == cr: below.append((r, d))
    if d > cd + 18: grid.setdefault(r % (1 << cd), [set(), set()])[0].add(r % (1 << (cd + 18)))
    if d > cd + 25: grid[r % (1 << cd)][1].add(r % (1 << (cd + 25)))
print("leaves", n, "max depth", dmax)
if len(sys.argv) > 4: assert n == int(sys.argv[4])
print("leaves below checkpoint %d mod 2^%d: %d" % (cr, cd, len(below)), "depth hist", sorted(collections.Counter(d for _, d in below).items()))
h = 0
while True:
    S = {r % (1 << (cd + h)) for r, d in below if d > cd + h}
    if not S: break
    print("  R_%d (depth %d) = %d" % (h, cd + h, len(S)), (sorted(S) if len(S) <= 3 else ""))
    h += 1
w = sorted(((len(b) / len(a), len(b), len(a), k) for k, (a, b) in grid.items()), reverse=True)[:4]
print("depth-%d prefixes with R18>0: %d ; sum R18 %d sum R25 %d ; worst R25/R18:" % (cd, len(grid), sum(len(a) for a, b in grid.values()), sum(len(b) for a, b in grid.values())))
for x in w: print("   ratio %.3f = %d/%d at %d mod 2^%d" % (x + (cd,)))
print("deepest leaves below checkpoint:", sorted(below, key=lambda x: -x[1])[:8])
