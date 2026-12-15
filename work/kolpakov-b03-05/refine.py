"""Light refinement of the coarse incidence (Pandoro93, stdlib, exact): how much of each coarse class survives the
licence filters, as BOUNDS (no full sole-issuer recursion; the exact lazy recursion in analyse.py was too slow for B03).
  Mark side:   selected terminals only (pick as landed), owner in the Keep superset (cats.keep_classes);
               reported: sum over records of exact record densities  (>= the exact union).
  Shield side: Carry-target classes whose parent meets the CheapSix superset (cats.cheapsix_classes); sum of exact
               per-gate densities (>= the exact union; coarse Carry classes overlap only ~1e-5).
Usage: python3 -I refine.py TILE"""
import sys, os, json, time
from fractions import Fraction
from collections import defaultdict
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import cats
from cats import meets, EDGES, keep_classes, cheapsix_classes
from measure import union, lunion
name = sys.argv[1]
C = json.load(open(os.path.join(HERE, name + '.census.json'))); R, M = C['R'], C['M']; sel = C['sel']
t0 = time.time()
kc = {}
for s in sel:
    o = tuple(s['owner'])
    if o not in kc: kc[o] = sorted(set((a, b) for _, _, a, b in keep_classes(*o)))
msum = Fraction(0); mcoarse = Fraction(0); per = defaultdict(Fraction); nz = 0
for s in sel:
    K = kc[tuple(s['owner'])]; j0, jp = s['j']; mcoarse += Fraction(1, jp)
    if not K: continue
    nz += 1
    d = union([(a, b, 'x') for a, b in K]) / jp          # exact density of this record's Keep-capable buyers in j
    msum += d; per[s['node']] += d
print('%s Mark side: selected incidences %d (Keep-capable %d); coarse selected sum %.8f ; Keep-filtered sum %.8f  (%.0fs)' % (
    name, len(sel), nz, float(mcoarse), float(msum), time.time() - t0))
print('  top issuers by Keep-filtered density sum:', [(k, '%.3g' % float(v)) for k, v in sorted(per.items(), key=lambda kv: -kv[1])[:8]])
print('  issuer 4575:', '%.4g' % float(per.get(4575, 0)), ' records', sum(1 for s in sel if s['node'] == 4575))
objs = []; csum = Fraction(0)
for nm, gi, f, g in EDGES:
    x = meets(g[0], g[1], R, M)
    if x is None: continue
    v0, vp = x; P = (f[0] + f[1] * v0, f[1] * vp)
    B0, B1 = g[0] + g[1] * v0, g[1] * vp; j0, jp = (B0 - R) // M, B1 // M
    csum += Fraction(1, jp)
    K = tuple(sorted(set((a, b) for _, a, b in cheapsix_classes(*P))))
    if K: objs.append((j0 % jp, jp, '%s[%d]' % (nm, gi), K))
cu = sum((union([((o[0] + o[1] * a) % (o[1] * b), o[1] * b, 'x') for a, b in o[3]]) for o in objs), Fraction(0))
print('%s Shield side: Carry targets %d (coarse sum %.8f) ; with CheapSix-superset parent: %d gates, sum of exact per-gate densities %.8f  (%.0fs)' % (
    name, sum(1 for nm, gi, f, g in EDGES if meets(g[0], g[1], R, M)), float(csum), len(objs), float(cu), time.time() - t0))
