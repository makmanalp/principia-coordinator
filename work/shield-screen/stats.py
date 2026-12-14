"""Measures: Foot ∩ H1, RShield, per-book CheapSix share rho_f, union bound for S0, Monte Carlo check."""
import sys, json, random, time
sys.path.insert(0, 'work/shield-screen')
from member import *
from fractions import Fraction as Fr
t0 = time.time()
def log(*a): print('[%6.1fs]' % (time.time() - t0), *a, flush=True)
H = Fr(1, 576)
foot = APSet()
for ctor, name in R['comp'].items():
    for g in L[name]:
        if g[0] % 576 == 82: foot.add((g[0] % g[1], g[1]))
fl = list(foot.items())
mF = measure(fl) / H; sF = sum(Fr(1, m) for r, m in fl) / H
log('Foot∩H1: classes', len(fl), 'relative measure', float(mF), 'sum 1/slope', float(sF))
rl = list(RS.items())
mR = measure(rl) / H
log('RShield: classes', len(rl), 'relative measure', float(mR))
res = {'foot_classes': len(fl), 'foot_rel': str(mF), 'foot_rel_float': float(mF), 'foot_sum_rel': float(sF),
       'rshield_rel': str(mR), 'rshield_rel_float': float(mR)}
# Foot by 3-adic exponent of the gate
byk = {}
for r, m in fl:
    k = v(m, 3); byk[k] = byk.get(k, Fr(0)) + Fr(1, m) / H
res['foot_sum_by_k'] = {k: float(x) for k, x in sorted(byk.items())}
log('Foot sum by k', res['foot_sum_by_k'])
# per-book CheapSix share
rho = {}; tcount = {}
for f0, f1, name, ctor in R['book']:
    tcs = APSet()
    for ap in CHEAP_ITEMS:
        tc = preimage(f0, f1, ap)
        if tc: tcs.add((tc[0] % tc[1], tc[1]))
    tl = list(tcs.items())
    rho[ctor] = measure(tl) if tl else Fr(0); tcount[ctor] = len(tl)
log('rho_f: books', len(rho), 'zero', sum(1 for x in rho.values() if x == 0), 'min/max nonzero',
    float(min(x for x in rho.values() if x)), float(max(rho.values())))
# union bound for S0 (Edge part) + DirectImages
seen = set(); U = Fr(0); contrib = []
bykU = {}
for f0, f1, name, ctor in R['book']:
    for i, g in enumerate(L[name]):
        if g[0] % 576 != 82 or g[1] % 576: continue
        key = (g[0], g[1], f0, f1)
        if key in seen: continue
        seen.add(key)
        c = rho[ctor] / g[1] / H
        U += c; contrib.append((float(c), ctor, i, g[0], g[1], f0, f1, float(rho[ctor])))
        k = v(g[1], 3); bykU[k] = bykU.get(k, Fr(0)) + c
dU = sum(Fr(1, s) for c, s in DIRECT) / H
log('union bound S0 (Edge) rel', float(U), 'DirectImages rel', float(dU), 'pairs', len(seen))
contrib.sort(reverse=True)
res.update({'s0_union_bound_rel': str(U), 's0_union_bound_float': float(U), 'direct_rel': float(dU),
            'rho': {k: [str(x), float(x), tcount[k]] for k, x in rho.items()},
            'union_by_k': {k: float(x) for k, x in sorted(bykU.items())}, 'top_pairs': contrib[:40],
            'pairs': len(seen)})
log('union bound by k', res['union_by_k'])
for c in contrib[:12]: log('  top', c)
json.dump(res, open('work/shield-screen/out_stats.json', 'w'), indent=1)
# Monte Carlo (exact pointwise membership at random b = 82 mod 576 below 576*2^90)
random.seed(20261214); N = int(sys.argv[1]) if len(sys.argv) > 1 else 300000
nf = nr = n0 = ns = nu = 0
for i in range(N):
    b = 82 + 576 * random.randrange(2**90)
    if not foot.has_point(b): continue
    nf += 1
    if RS.has_point(b): nr += 1
    if s0(b): n0 += 1; ns += 1; continue
    r = shield(b, 8)
    if r: ns += 1
    elif r is None: nu += 1
log('MC N', N, 'Foot', nf, 'RShield', nr, 'S0', n0, 'Shield', ns, 'undecided', nu)
res['mc'] = {'N': N, 'foot': nf, 'rshield': nr, 's0': n0, 'shield': ns, 'undecided': nu, 'seed': 20261214}
json.dump(res, open('work/shield-screen/out_stats.json', 'w'), indent=1)
