"""Factored form of the exact Shield and a pointwise / classwise membership test.

  S0(c)     = RShield(c) and (DirectImages(c) or exists Book (f, gs), g in gs, t >= 0: c = g(t), CheapSix(f(t)))
  Shield(c) = S0(c) or exists Registered (f', rs), r in rs, t >= 0: c = r.gate(t), c % 576 = 82, Shield(f'(t))

Inputs: registry.json (extract.py), out_rshield.json and out_cheapsix.json (screen.py)."""
import json, sys
sys.path.insert(0, 'work/shield-screen')
from apset import *
R = json.load(open('work/shield-screen/registry.json'))
L = R['lists']
RS = APSet()
for r, m in json.load(open('work/shield-screen/out_rshield.json'))['aps']: RS.add((r, m), check=False)
CHEAP = APSet()
for r, m in json.load(open('work/shield-screen/out_cheapsix.json')): CHEAP.add((r, m), check=False)
CHEAP_ITEMS = list(CHEAP.items())
DIRECT = [(c, s) for c, s in R['direct']]
# Edge pairs (g0, g1, f0, f1), indexed by gate modulus and residue
EDGE = {}; NPAIR = 0
for f0, f1, name, ctor in R['book']:
    for i, g in enumerate(L[name]):
        EDGE.setdefault(g[1], {}).setdefault(g[0] % g[1], []).append((g[0], f0, f1, ctor, i)); NPAIR += 1
TRANS = {}
for f0, f1, name, ctor in R['trans']:
    for i, g in enumerate(L[name]):
        if g[0] % 576 == 82 and g[1] % 576 == 0:
            TRANS.setdefault(g[1], {}).setdefault(g[0] % g[1], []).append((g[0], f0, f1, ctor, i))

def demanded(c, why=None):
    for c0, s in DIRECT:
        if c >= c0 and (c - c0) % s == 0:
            if why is not None: why.append(('direct', c0, s))
            return True
    for g1, d in EDGE.items():
        for g0, f0, f1, ctor, i in d.get(c % g1, ()):
            if c >= g0:
                b = f0 + f1 * ((c - g0) // g1)
                if CHEAP.has_point(b):
                    if why is not None: why.append(('edge', ctor, i, b))
                    return True
    return False

def s0(c, why=None):
    return c % 576 == 82 and RS.has_point(c) and demanded(c, why)

def shield(c, depth=8, why=None, _memo={}):
    """exact up to `depth` Transition steps; returns True/False, or None if the depth cap was hit undecided."""
    if s0(c, why): return True
    if c % 576 != 82: return False
    if depth == 0: return None
    und = False
    for g1, d in TRANS.items():
        for g0, f0, f1, ctor, i in d.get(c % g1, ()):
            if c >= g0:
                b = f0 + f1 * ((c - g0) // g1)
                r = shield(b, depth - 1, why)
                if r:
                    if why is not None: why.append(('trans', ctor, i, b))
                    return True
                if r is None: und = True
    return None if und else False

def s0_on(cl):
    """S0 ∩ class cl=(r, M) as an APSet (exact, one-sided progressions)."""
    out = APSet()
    for c0, s in DIRECT:
        x = crt_pair(c0, s, cl[0], cl[1])
        if x: out.add(x)
    h = crt_pair(cl[0], cl[1], 82, 576)
    if h is None: return out
    rs_items = list(RS.items())
    for g1, d in EDGE.items():
        for res, pairs in d.items():
            for g0, f0, f1, ctor, i in pairs:
                tcl = preimage(g0, g1, h)
                if tcl is None: continue
                bcl = image(f0, f1, tcl)            # callers f(t) with g(t) in the class
                for ap in CHEAP_ITEMS:
                    y = crt_pair(bcl[0], bcl[1], ap[0], ap[1])
                    if y is None: continue
                    tc = preimage(f0, f1, y)
                    im = image(g0, g1, tc)
                    if RS.covered(im): out.add(im)
                    else:
                        for q in rs_items:
                            z = crt_pair(im[0], im[1], q[0], q[1])
                            if z: out.add(z)
    return out

def shield_on(cl, depth=4):
    """Shield ∩ class, exact if the returned flag `complete` is True (no Transition preimage left unexplored)."""
    out = s0_on(cl)
    complete = True
    h = crt_pair(cl[0], cl[1], 82, 576)
    if h is None: return out, True
    for g1, d in TRANS.items():
        for res, pairs in d.items():
            for g0, f0, f1, ctor, i in pairs:
                tcl = preimage(g0, g1, h)
                if tcl is None: continue
                if depth == 0: complete = False; continue
                sub, comp = shield_on(image(f0, f1, tcl), depth - 1)
                complete = complete and comp
                for ap in sub.items():
                    tc = preimage(f0, f1, ap)
                    if tc: out.add(image(g0, g1, tc))
    return out, complete

if __name__ == '__main__':
    print('edge pairs', NPAIR, 'gate moduli', len(EDGE), 'trans gate classes', sum(len(d) for d in TRANS.values()))
