"""Replay of ryansandford's COARSE incidence format (n-55fbee1463): every primitive edge form meeting the tile and every
CarrySix Edge target gate meeting the tile is one class ("issuer" = class); no pick selection, no Keep, no CheapSix filter.
Pandoro93, stdlib, exact.  Usage: python3 -I coarse.py TILE   (needs TILE.census.json)"""
import sys, os, json
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from measure import union, count_hist
from cats import meets, EDGES, IMG, TRANS, wide, sfoot
name = sys.argv[1]
C = json.load(open(os.path.join(HERE, name + '.census.json'))); R, M = C['R'], C['M']
def jc(B0, B1):
    assert (B0 - R) % M == 0 and B1 % M == 0; return ((B0 - R) // M, B1 // M)
prim = []
for o in C['occ']:
    g0, g1 = o['form']; w0, per = o['u']
    j0, jp = jc(g0 + g1 * w0, g1 * per); prim.append((j0, jp, 'P%d.%d' % (o['node'], o['edge'])))
carry = []
for nm, gi, f, g in EDGES:
    x = meets(g[0], g[1], R, M)
    if x: j0, jp = jc(g[0] + g[1] * x[0], g[1] * x[1]); carry.append((j0, jp, 'C%s[%d]' % (nm, gi)))
dirs = []
for i, f in IMG.items():
    x = meets(f[0], f[1], R, M)
    if x: j0, jp = jc(f[0] + f[1] * x[0], f[1] * x[1]); dirs.append((j0, jp, 'D%d' % i))
wides = [(k, i) for k, l in wide.items() for i, g in enumerate(l) if meets(g[0], g[1], R, M)]
trans = [(n, gi) for n, gi, f, g in TRANS if meets(g[0], g[1], R, M)]
f8 = lambda q: '%.8f' % float(q)
print('tile %s  B = %d + %d j ; densities in j' % (name, R, M))
print('Wide gate forms %d meeting %d ; Transition receipt targets %d meeting %d ; Direct rays meeting %s' % (
    sum(map(len, wide.values())), len(wides), len(TRANS), len(trans), [d[2] for d in dirs]))
for lab, its in (('primitive Mark forms', prim), ('Carry-target Foot/Wide gates', carry), ('Direct rays', dirs)):
    if not its: print('%s: 0' % lab); continue
    h = count_hist(sorted(its))
    print('%s: %d forms (%d nodes/books) ; sum %s ; union %s ; exactly-one %s ; >=2 %s' % (
        lab, len(its), len(set(x[2].split('.')[0].split('[')[0] for x in its)), f8(sum(Fraction(1, x[1]) for x in its)),
        f8(union(its)), f8(h['1']), f8(h['>=2'])))
allits = sorted(prim + carry + dirs)
h = count_hist(allits); U = union(allits)
print('COMBINED histogram: 0 issuer classes %s ; exactly 1 %s ; >=2 %s ; union %s' % (f8(1 - U), f8(h['1']), f8(h['>=2']), f8(U)))
print('  exact: union = %s' % U if len(str(U)) < 200 else '  (exact fraction has %d digits)' % len(str(U)))
print('  as a fraction of all height-one buyers (x 1/%d): union %.4g, clean %.6g' % (M // 576, float(U) / (M // 576), float(1 - U) / (M // 576)))
