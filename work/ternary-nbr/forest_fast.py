"""Fast driver for the ternary forest on a big pool: same derive/valid_on/priced/find_chain/replay as
principia/affine/ternary.py, but hops are indexed by 3-adic domain so each class looks up only the hops valid on it.
Usage: python3 -I work/ternary-nbr/forest_fast.py POOL[,POOL...] A S SHIFT EMAX OUT
Several pools (J, P, ...) are concatenated and deduplicated by (kind, k, xw, lower label, class); P hops carry their refined
class (ternary_paired), so derive/priced/replay need nothing special."""
import json, sys, time
from fractions import Fraction
sys.path.insert(0, '.')
from principia.affine import ternary as TN, config

pool_path, A, S, shift, emax, out = sys.argv[1:7]
A = config.parse_int(A) + config.parse_int(shift); S = config.parse_int(S); emax = int(emax)
line = TN.Line(A, S)
t0 = time.time()
pool, seen = [], set()
for pp in pool_path.split(","):
    for h in TN.load_pool(pp):
        key = (h.kind, h.k, h.xw, h.lo, h.cls)
        if key not in seen:
            seen.add(key)
            pool.append(h)
    print("loaded", pp, len(pool), flush=True)
idx = {}
for i, h in enumerate(pool):
    TN.derive(line, h)
    if h.dom is not None and h.up is not None:
        idx.setdefault(h.dom, []).append(h)
    if i % 50000 == 0:
        print("derive %d/%d %.0fs" % (i, len(pool), time.time() - t0), flush=True)
nd = sum(len(v) for v in idx.values())
print("derived %d, with domain %d, domain keys %d; max e1 %d; %.0fs" % (len(pool), nd, len(idx),
      max(e for e, _ in idx), time.time() - t0), flush=True)
from collections import Counter
print("domain depth histogram:", sorted(Counter(e for (e, n) in idx for _ in idx[(e, n)]).items()), flush=True)

def valid(r, e):
    hs = []
    for e1 in range(0, e + 1):
        for h in idx.get((e1, r % 3 ** e1), ()):
            if not TN.priced(line, h, r, e):
                hs.append(h)
    return hs

leaves, opened, stack, n = [], [], [(0, 0)], 0
while stack:
    r, e = stack.pop(); n += 1
    hs = valid(r, e)
    ch = TN.find_chain(line, hs)
    if ch is not None:
        leaves.append(TN.Leaf(r, e, ch))
    elif e < emax:
        for d in (2, 1, 0):
            stack.append((r + d * 3 ** e, e + 1))
    else:
        opened.append((r, e))
    if n % 500 == 0:
        print("classes %d, leaves %d, open %d, stack %d, %.0fs" % (n, len(leaves), len(opened), len(stack), time.time() - t0), flush=True)
kr, dis = TN.tiling([(L.r, L.e) for L in leaves] + opened)
bad = [(L.r, L.e) for L in leaves if TN.replay_leaf(line, L)]
m = sum(Fraction(1, 3 ** e) for r, e in opened)
print("pool %d; leaves %d, open classes %d (open measure %s = %.4f); Kraft %s, disjoint %s; replay failures %d; %.0fs"
      % (len(pool), len(leaves), len(opened), m, float(m), kr, dis, len(bad), time.time() - t0), flush=True)
print("leaf depth histogram:", sorted(Counter(L.e for L in leaves).items()))
print("hop kinds in leaves:", sorted(Counter(h.kind for L in leaves for h, _ in L.chain).items()),
      "chain lengths:", sorted(Counter(len(L.chain) for L in leaves).items()))
json.dump({"leaves": [{"r": L.r, "e": L.e, "chain": [{"src": h.src, "k": h.k, "fwd": fw, "lo": TN.lab_str(h.lo),
            "up": TN.lab_str(h.up)} for h, fw in L.chain]} for L in leaves], "open": opened}, open(out, "w"))
