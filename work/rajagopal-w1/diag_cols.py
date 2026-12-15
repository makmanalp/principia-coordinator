"""Diagnose count differences at the 1024 and 4096 columns: direct hit() on every pair, all j in 1..66."""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from w1lib import hit
LOWH = {-4: 541, -3: 106, -2: 78, -1: 1408, 1: 136, 2: 774, 3: 217, 4: 181}
have = {}
for line in open(sys.argv[1]):
    r, c, H, j = map(int, line.split())
    have[(r, c)] = (H, j)
pairs = [(r, c) for c in sorted(LOWH) for r in range(LOWH[c] - 3) if 2 ** r + c >= 0]
un = [p for p in pairs if p not in have]
print('unresolved after 4096:', len(un))
for H in (256, 1024, 4096):
    rows = []
    for (r, c) in un:
        n = 808 + 66 * (2 ** r + c)
        js = [j for j in range(1, 67) if hit(n, 1, j, 1, H)]
        if js:
            rows.append((r, c, js))
    print('H=%d: unresolved pairs with some hit j in 1..66: %d' % (H, len(rows)))
    for row in rows[:40]:
        print('   ', row)
