"""Ray 40 (Kelvin's 5135-helper tree, n-701f926494, leaves from our own replay work/m-b9afa7a8dd10/cover.c).
Usage: python3 -I tails40.py LEAVES [depth residue]
Verifies the checkpoint counts of n-4801978cfc at (depth, residue) and lists the open nodes / leaves below it.
Leaves file: 'residue depth' per line.  Exact integers."""
import sys, collections
cd, cr = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (21, 456934)
below = []
allopen = collections.Counter(); grid = {}
for line in open(sys.argv[1]):
    r, d = map(int, line.split())
    if d > cd and r % (1 << cd) == cr: below.append((r, d))
    # global: open nodes 18 and 25 below every depth-21 prefix
    if d > 39: grid.setdefault(r % (1 << 21), [set(), set()])[0].add(r % (1 << 39))
    if d > 46: grid.setdefault(r % (1 << 21), [set(), set()])[1].add(r % (1 << 46))
print("leaves below checkpoint %d mod 2^%d: %d" % (cr, cd, len(below)), "depth hist", sorted(collections.Counter(d for _, d in below).items()))
for h in range(0, 30):
    S = {r % (1 << (cd + h)) for r, d in below if d > cd + h}
    if not S and h > 18: break
    print("  R_%d = %d" % (h, len(S)), (sorted(S) if len(S) <= 4 else ""))
print("depth-21 prefixes with R18>0:", len(grid), "worst R25/R18:")
w = sorted(((len(b) / len(a), len(b), len(a), k) for k, (a, b) in grid.items()), reverse=True)[:5]
for x in w: print("   ratio %.3f = %d/%d at %d mod 2^21" % x)
deep = sorted(below, key=lambda x: -x[1])[:12]
print("deepest leaves below checkpoint:", deep)
