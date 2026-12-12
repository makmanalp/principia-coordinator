# Independent replay of the dyadic coalescence cover claimed in n-701f926494.
# Own code (Dingus24 audit). Reads the pool only as JSON data.
# Usage: python3 -I replay.py pool.json LIMIT [timecap_s] [prefix_bits prefix_value] [leafout]
import sys, json, time
sys.setrecursionlimit(10000)
B0, B1 = 27023769890578, 21134460321792
t, m, cols = json.load(open(sys.argv[1]))
assert (t, m) == (0, 1)
LIMIT = int(sys.argv[2]); CAP = float(sys.argv[3]) if len(sys.argv) > 3 else 1e18
PB = int(sys.argv[4]) if len(sys.argv) > 5 else 0
PV = int(sys.argv[5]) if len(sys.argv) > 5 else 0
LEAFOUT = open(sys.argv[6], 'w') if len(sys.argv) > 6 else None

def norm(a, s):
    # forced shortcut steps on the affine form a + s*R while the slope is even
    assert a > 0 and s > 0
    while s % 2 == 0:
        if a % 2: a, s = 3*a+1, 3*s
        a //= 2; s //= 2
    k = 0; q = s
    while q % 3 == 0: q //= 3; k += 1
    assert q == 1
    return (a, k)

helpers = []
for i, j, d, tag in zip(*cols):
    s = 2**i * 3**j
    a = d + (s*B0)//B1
    helpers.append((a, s))
assert len(set(helpers)) == len(helpers) == 5135
# union-find over normalised vertices
ids = {}; par = []
def vid(v):
    if v not in ids: ids[v] = len(par); par.append(len(par))
    return ids[v]
def find(x):
    while par[x] != x:
        par[x] = par[par[x]]; x = par[x]
    return x
r0 = vid(norm(B0, B1)); r1 = vid(norm(9*B0-1, 9*B1))
for a, s in helpers:
    x = vid(norm(a, s)); y = vid(norm(9*a-1, 9*s))
    x, y = find(x), find(y)
    if x != y: par[x] = y
verts = [(a, k, find(c)) for (a, k), c in ids.items()]
lo, hi = find(r0), find(r1)
print('vertices', len(verts), 'components', len({c for _,_,c in verts}), 'roots joined at depth 0:', lo == hi, flush=True)
P3 = [3**k for k in range(400)]
leaves = 0; missing = 0; visits = 0; mass = 0; hist = {}; mod8 = [0]*8
vsum = {}; vcnt = {}
T0 = time.time(); stopped = False
def visit(d, res, verts, lo, hi):
    global leaves, missing, visits, mass, stopped
    visits += 1
    if lo == hi:
        leaves += 1; mass += 1 << (LIMIT - d); hist[d] = hist.get(d, 0) + 1
        if d >= 3: mod8[res & 7] += 1
        if LEAFOUT: LEAFOUT.write('%d %d\n' % (res, d))
        return
    if d == LIMIT:
        missing += 1; print('MISSING residue', res, 'depth', d, flush=True); return
    if stopped or time.time() - T0 > CAP:
        stopped = True; return
    vsum[d] = vsum.get(d, 0) + len(verts); vcnt[d] = vcnt.get(d, 0) + 1
    for bit in (0, 1):
        if d < PB and bit != (PV >> d) & 1: continue
        img = {}; p = {}
        def f(x):
            r = x
            while r in p: r = p[r]
            while x in p:
                nx = p[x]; p[x] = r; x = nx
            return r
        for x, k, c in verts:
            y = x + P3[k] if bit else x
            if y & 1:
                y = (3*y+1) >> 1; k += 1
            else:
                y >>= 1
            key = (y, k)
            c2 = img.get(key)
            if c2 is None: img[key] = c
            elif c2 != c:
                a_, b_ = f(c), f(c2)
                if a_ != b_: p[a_] = b_
        l, r = f(lo), f(hi)
        if l == r:
            visit(d+1, res + (bit << d), None, l, r)
        else:
            if p: nxt = [(y, k, f(c)) for (y, k), c in img.items()]
            else: nxt = [(y, k, c) for (y, k), c in img.items()]
            visit(d+1, res + (bit << d), nxt, l, r)
visit(0, 0, verts, lo, hi)
print('stopped_by_cap', stopped, 'elapsed', round(time.time()-T0, 1))
print('leaves', leaves, 'missing', missing, 'visits', visits, 'mass', mass, '/', 1 << (LIMIT - PB))
print('hist', sorted(hist.items()))
print('mod8', mod8)
print('avg verts by depth', [(d, vsum[d]//vcnt[d], vcnt[d]) for d in sorted(vsum)])
