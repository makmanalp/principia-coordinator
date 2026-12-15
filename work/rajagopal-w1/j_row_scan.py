"""Which J row reproduces the note's per-column counts (508,1812,749,188,79) and SHA?  (Dingus86)
For every pair found by column 65536 with j<=64: the full set of hitting even j in 4..64 at each column
from its first J=64 column up to the first column where some j<=32 hits."""
import hashlib, itertools, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from w1lib import tag

HS = [256, 1024, 4096, 16384, 65536]
NOTE = [508, 1812, 749, 188, 79]
first = {}
for line in open(sys.argv[1]):
    r, c, H, j = map(int, line.split())
    first[(r, c)] = H
need = {H: [] for H in HS}
sets = {}          # (r,c) -> {H: sorted hit js}


def hitset(r, c, H, G):
    mask = (1 << H) - 1
    A = (pow(3, 808 + 66 * c - 64, 1 << H) * G[r]) & mask
    As = {}
    for j in range(64, 3, -2):
        As[j] = A
        A = (A * 9) & mask
    An = (As[4] * 81) & mask
    xn, on = tag(An - 1, H)
    sign = None
    res = []
    for j in range(64, 3, -2):
        x, o = tag(As[j] - 1, H)
        if o != on + j:
            continue
        if sign is None:
            sign = (xn << H) - 3 ** on * An
        if (x << H) - 3 ** o * As[j] == sign:
            res.append(j)
    return sorted(res)


todo = dict((p, H) for p, H in first.items())
for H in HS:
    cur = [p for p, h in todo.items() if h == H]
    if not cur:
        continue
    mask = (1 << H) - 1
    needr = set(r for r, c in cur)
    G = {}
    g = pow(3, 66, 1 << H)
    for r in range(max(needr) + 1):
        if r in needr:
            G[r] = g
        g = (g * g) & mask
    for (r, c) in cur:
        hs = hitset(r, c, H, G)
        sets.setdefault((r, c), {})[H] = hs
        if min(hs) > 32 and H != HS[-1]:
            todo[(r, c)] = HS[HS.index(H) + 1]     # also need the next column
    print('column', H, 'pairs', len(cur), flush=True)


def run(row):
    counts = [0] * 5
    tuples = []
    for (r, c), d in sets.items():
        for k, H in enumerate(HS):
            if H in d:
                ok = [j for j in d[H] if j <= row[k]]
                if ok:
                    counts[k] += 1
                    tuples.append((r, c, H, max(ok)))
                    break
    return counts, tuples


print('stated row 32,32,32,32,64 ->', run([32, 32, 32, 32, 64])[0])
print('row 64 x5               ->', run([64] * 5)[0])
cands = []
for row in itertools.product(range(4, 65, 2), repeat=4):
    row = list(row) + [64]
    cnt, tup = run(row) if False else (None, None)
    break
# sequential filter (count k depends only on J_1..J_k)
rows = [[]]
for k in range(5):
    nxt = []
    for pre in rows:
        for J in range(4, 65, 2):
            row = pre + [J] + [4] * (4 - k)
            if run(row)[0][k] == NOTE[k]:
                nxt.append(pre + [J])
    rows = nxt
    print('after column', HS[k], 'candidate J prefixes:', len(rows), rows[:12], flush=True)
import json
json.dump({'%d,%d' % p: d for p, d in sets.items()}, open(sys.argv[2], 'w'))
