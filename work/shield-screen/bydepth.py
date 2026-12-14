"""Density by depth.
(a) CheapSix: share kappa(a, k) of the classes mod 2^a 3^k inside 946 mod 4608 that meet CheapSix (exact).
(b) Shield seed S0: union bound U(i) = sum over Edge pairs (g, f) of rho_f(i) / g1, where rho_f(i) is the share of
    t-classes mod 2^i (3-adic part exact) that meet T_f = f^{-1}(CheapSix); U(i) decreases to the exact union bound."""
import sys, json, time
sys.path.insert(0, 'work/shield-screen')
from member import *
from fractions import Fraction as Fr
t0 = time.time()
def log(*a): print('[%6.1fs]' % (time.time() - t0), *a, flush=True)
out = {}
tab = {}
for a in (9, 17, 25, 33, 41, 64):
    for k in (2, 6, 10, 40):
        M = 2**a * 3**k
        s = set()
        for r, m in CHEAP_ITEMS:
            g = gcd(m, M); s.add((r % g, g))
        tab['%d,%d' % (a, k)] = float(measure(list(s)) * 4608)
    log('kappa a=%d' % a, [round(tab['%d,%d' % (a, k)], 5) for k in (2, 6, 10, 40)])
out['kappa'] = tab
H = Fr(1, 576)
levels = (0, 6, 12, 18, 24, 64)
U = {i: Fr(0) for i in levels}
for n, (f0, f1, name, ctor) in enumerate(R['book']):
    tcs = set()
    for ap in CHEAP_ITEMS:
        tc = preimage(f0, f1, ap)
        if tc: tcs.add((tc[0] % tc[1], tc[1]))
    w = sum(Fr(1, g[1]) for g in {(g[0], g[1]) for g in L[name] if g[0] % 576 == 82}) / H
    for i in levels:
        s = set()
        for r, m in tcs:
            g = m // 2**max(0, v(m, 2) - i); s.add((r % g, g))
        U[i] += measure(list(s)) * w if s else 0
    if n % 100 == 0: log('book', n)
out['U'] = {i: float(x) for i, x in U.items()}
log('U(i)', out['U'])
json.dump(out, open('work/shield-screen/out_bydepth.json', 'w'), indent=1)
