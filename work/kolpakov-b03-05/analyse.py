"""Evaluated issuer incidence on a height-one tile (Keep on every selected owner, Shield occurrence types), with exact
densities and the sole-issuer histogram.  Pandoro93, stdlib, exact integers and Fractions; no sampling.
Usage: python3 -I analyse.py TILE        (needs TILE.census.json from census.py) -> TILE.incidence.json + summary
Everything is a SUPERSET by congruence (as in kolpakov-b16/licence.py): a class listed here CAN carry a Mark / Shield;
a class not listed cannot (for every j >= 0)."""
import sys, json, os
from math import gcd
from fractions import Fraction
from collections import defaultdict, Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cats
from cats import meets, keep_classes, cheapsix_classes, EDGES, IMG, TRANS
name = sys.argv[1]
C = json.load(open(os.path.join(HERE, name + '.census.json')))
R, M = C['R'], C['M']; sel = C['sel']
ufrac = Fraction(M // 576, 1) ** -1          # tile density among all buyers B = 82 mod 576
def jcls(B0, B1):
    assert (B0 - R) % M == 0 and B1 % M == 0; return ((B0 - R) // M, B1 // M)
items = []   # (j0, jp, issuer, kind, detail)
# ---------- Mark side: Keep superset on each selected owner progression ----------
# One "record" = one selected (chart, Used terminal) incidence on the tile: owner O0+O1 s, buyer j0+jp s (same s).
# Its Mark-capable buyers are j0 + jp*K where K = union of the Keep-superset classes of s.
kc = {}
for s in sel:
    o = tuple(s['owner'])
    if o not in kc: kc[o] = keep_classes(*o)
nhit = 0; keep_by_branch = Counter(); recs = []
for idx, s in enumerate(sel):
    hits = kc[tuple(s['owner'])]
    for br, gate, s0, sp in hits: nhit += 1; keep_by_branch[br] += 1
    if hits:
        recs.append(dict(idx=idx, issuer='M%d' % s['node'], j=tuple(s['j']), K=sorted(set((s0, sp) for _, _, s0, sp in hits)),
                         branches=Counter(br for br, _, _, _ in hits)))
print('== %s: Mark side ==' % name)
print('selected incidences %d over %d owner progressions; Keep-superset hits (incidence, gate) %d by branch %s' % (
    len(sel), len(kc), nhit, dict(keep_by_branch)))
print('selected owner progressions with >=1 Keep hit: %d of %d ; incidences with >=1 hit: %d' % (sum(1 for o in kc if kc[o]), len(kc), len(recs)))
# ---------- Shield side ----------
print('== %s: Shield side ==' % name)
dirs = []
for i, f in IMG.items():
    x = meets(f[0], f[1], R, M)
    if x:
        B0, B1 = f[0] + f[1] * x[0], f[1] * x[1]; dirs.append((i, jcls(B0, B1)))
        items.append((jcls(B0, B1)[0], jcls(B0, B1)[1], 'S:Direct.ray%d' % i, 'Shield', dict(ray=i, form=f)))
print('DirectImages rays meeting the tile:', [(i, 'j = %d mod %d' % j) for i, j in dirs])
carry = []; nwit = 0; crecs = []
for nm, gi, f, g in EDGES:
    x = meets(g[0], g[1], R, M)
    if x is None: continue
    v0, vp = x
    P = (f[0] + f[1] * v0, f[1] * vp); Bf = (g[0] + g[1] * v0, g[1] * vp); jj = jcls(*Bf)
    assert P[0] % 4608 == 946 and P[1] % 4608 == 0          # edge_six
    wits = cheapsix_classes(*P)
    carry.append(dict(gate=(nm, gi), v=(v0, vp), parent=P, j=jj, wits=wits))
    nwit += len(wits)
    if wits:   # one record per gate: buyer class jj, CheapSix-capable sub-classes of its parameter
        crecs.append(dict(idx=None, issuer='S:Carry.%s[%d]' % (nm, gi), j=jj, K=sorted(set((s0, sp) for _, s0, sp in wits)),
                          detail=dict(parent=P, kinds=dict(Counter(w[0].split('.')[0].split('[')[0] for w in wits)))))
print('Carry gates (CarrySix Edge targets) meeting the tile: %d ; parents all 946 mod 4608 (edge_six) ; CheapSix-superset witnesses %d at %d gates' % (
    len(carry), nwit, sum(1 for c in carry if c['wits'])))
# Transition: target value r.gate.form t meets the tile; source value f t must itself be Shield.
def seedable(b0, b1, depth=0):
    """superset: sub-classes (s0, sp, why) of the source progression b0 + b1 s that can be Shield: Direct ray, Carry target
    with a CheapSix parent, or (recursively, depth <= 3) a Transition target with a seedable source"""
    out = []
    for i, f in IMG.items():
        x = meets(b0, b1, f[0], f[1])
        if x: out.append((x[0], x[1], 'Direct.ray%d' % i))
    for nm, gi, f, g in EDGES:
        x = meets(b0, b1, g[0], g[1])     # b0 + b1 s = g0 + g1 v
        if x is None: continue
        s0, sp = x
        # v as affine in k (s = s0 + sp k): parent f0 + f1 v ; test CheapSix on it
        a0 = b0 + b1 * s0 - g[0]; a1 = b1 * sp
        if a0 < 0: k = (-a0 + a1 - 1) // a1; a0 += a1 * k; s0 += sp * k
        assert a0 % g[1] == 0 and a1 % g[1] == 0
        v0, v1 = a0 // g[1], a1 // g[1]
        for wn, k0, kp in cheapsix_classes(f[0] + f[1] * v0, f[1] * v1):
            out.append(((s0 + sp * k0) % (sp * kp), sp * kp, 'Carry.%s[%d]<-%s' % (nm, gi, wn)))
    if depth < 3:
        for n2, gi2, f2, g2 in TRANS:
            x = meets(b0, b1, g2[0], g2[1])
            if x is None: continue
            s0, sp = x
            a0 = b0 + b1 * s0 - g2[0]; a1 = b1 * sp
            if a0 < 0: k = (-a0 + a1 - 1) // a1; a0 += a1 * k; s0 += sp * k
            t0, t1 = a0 // g2[1], a1 // g2[1]
            for k0, kp, why in seedable(f2[0] + f2[1] * t0, f2[1] * t1, depth + 1):
                out.append(((s0 + sp * k0) % (sp * kp), sp * kp, 'Trans.%s[%d]<-%s' % (n2, gi2, why)))
    return out
trans = []
for n, gi, f, g in TRANS:
    x = meets(g[0], g[1], R, M)
    if x is None: continue
    t0, tp = x
    src = (f[0] + f[1] * t0, f[1] * tp); jj = jcls(g[0] + g[1] * t0, g[1] * tp)
    sd = seedable(*src)
    trans.append(dict(lab=(n, gi), j=jj, source=src, seeds=sd))
    for s0, sp, why in sd:
        items.append(((jj[0] + jj[1] * s0) % (jj[1] * sp), jj[1] * sp, 'S:Trans.%s[%d]' % (n, gi), 'Shield', dict(source_seed=why)))
print('Transition targets meeting the tile: %d ; with a Shield-seedable source (superset, depth 3): %d' % (
    len(trans), sum(1 for t in trans if t['seeds'])))
# ---------- exact measures ----------
for it in items:   # Direct/Transition items become records with K = everything
    recs.append(dict(idx=None, issuer=it[2], j=(it[0], it[1]), K=[(0, 1)], detail=it[4]))
recs += crecs
from measure import compat, nextp, union, solerec
sole = defaultdict(Fraction); multi = [Fraction(0)]
sys.setrecursionlimit(20000)
# Coarse-then-fine exact recursion over j.  A record's coarse class (j0, jp) contains all its expanded classes, so a node
# meeting coarse classes of ONE issuer only is settled by a union of that issuer's expanded classes; nodes where coarse
# classes of two issuers fully overlap are finished on the expanded classes (measure.solerec).
def expand(k, r=0, N=1):
    rc = recs[k]; j0, jp = rc['j']
    out = [((j0 + jp * s0) % (jp * sp), jp * sp, rc['issuer']) for s0, sp in rc['K']]
    return [x for x in out if compat(x[0], x[1], r, N)] if N > 1 else out
acc = dict(U=Fraction(0), UM=Fraction(0), US=Fraction(0)); per = defaultdict(Fraction); stats = Counter()
def settle(its, r, N):
    u = union(its, r, N); acc['U'] += u
    acc['UM'] += union([x for x in its if x[2][0] == 'M'], r, N); acc['US'] += union([x for x in its if x[2][0] == 'S'], r, N)
    for x in set(i[2] for i in its): per[x] += union([i for i in its if i[2] == x], r, N) if len(set(i[2] for i in its)) > 1 else u
def coarse(ks, r, N):
    if not ks: return
    iss = set(recs[k]['issuer'] for k in ks)
    if len(iss) == 1:
        its = sorted(set(x for k in ks for x in expand(k, r, N)))
        if its:
            stats['single'] += 1; u = union(its, r, N); x = next(iter(iss))
            acc['U'] += u; acc['UM' if x[0] == 'M' else 'US'] += u; per[x] += u; sole[x] += u
        return
    if any(N % recs[k]['j'][1] == 0 for k in ks):
        stats['fine'] += 1
        its = sorted(set(x for k in ks for x in expand(k, r, N)))
        settle(its, r, N); solerec(its, r, N, sole, multi); return
    p = nextp([recs[k]['j'] for k in ks], N)
    for c in range(p):
        r2 = r + N * c; N2 = N * p
        sub = [k for k in ks if compat(recs[k]['j'][0], recs[k]['j'][1], r2, N2)]
        if sub: coarse(sub, r2, N2)
coarse(list(range(len(recs))), 0, 1)
U, UM, US = acc['U'], acc['UM'], acc['US']
print('records %d (Mark %d, Shield %d); coarse recursion: single-issuer nodes %d, fine nodes %d' % (
    len(recs), sum(1 for r in recs if r['issuer'][0] == 'M'), sum(1 for r in recs if r['issuer'][0] == 'S'), stats['single'], stats['fine']))
recdens = {k: union(expand(k)) for k in range(len(recs))}
assert sum(sole.values()) + multi[0] == U
print('== %s: exact densities (within the tile; x 1/%d for all buyers) ==' % (name, M // 576))
print('distinct issuers %d (Mark %d, Shield %d)' % (len(per), sum(1 for x in per if x[0] == 'M'), sum(1 for x in per if x[0] == 'S')))
f = lambda q: '%.6g' % float(q)
print('possibly Stalled (Mark-capable or Shield-capable):', f(U), ' all buyers:', f(U * ufrac))
print('  Mark-capable:', f(UM), '  Shield-capable:', f(US))
print('  clean (no issuer at all):', f(1 - U), '  all buyers:', f((1 - U) * ufrac))
print('  sole-issuer total:', f(sum(sole.values())), '  >=2 issuers:', f(multi[0]))
top = sorted(sole.items(), key=lambda kv: -kv[1])
print('sole-issuer histogram (top 30 by density within tile; degree = density of all classes of that issuer):')
for x, q in top[:30]:
    print('   %-30s sole %.6g  degree %.6g  all-buyers sole %.4g' % (x, float(q), float(per[x]), float(q * ufrac)))
for x in ('M4575', 'M4244', 'M4160', 'M2526'):
    if x in per: print('   [%s] sole %.6g degree %.6g ; records %d' % (x, float(sole.get(x, 0)), float(per[x]), sum(1 for r in recs if r['issuer'] == x)))
import gzip
with gzip.open(os.path.join(HERE, name + '.records.jsonl.gz'), 'wt') as fo:
    for k, rc in enumerate(recs):
        d = dict(issuer=rc['issuer'], j=rc['j'], dens=str(recdens[k]), nK=len(rc['K']))
        if rc['idx'] is not None:
            s = sel[rc['idx']]; d.update(root=s['root'], owner=s['owner'], t=s['t'], K=rc['K'], branches=rc['branches'])
        else: d.update(detail=rc.get('detail'))
        fo.write(json.dumps(d, default=str) + '\n')
json.dump(dict(tile=name, R=R, M=M, direct=dirs, ncarry=len(carry), carry_hit=[dict(gate=c['gate'], j=c['j'], parent=c['parent'], nwits=len(c['wits'])) for c in carry if c['wits']], ntrans=len(trans),
               sole={k: str(v) for k, v in sole.items()}, degree={k: str(v) for k, v in per.items()},
               U=str(U), UM=str(UM), US=str(US), multi=str(multi[0])), open(os.path.join(HERE, name + '.incidence.json'), 'w'), default=str)
