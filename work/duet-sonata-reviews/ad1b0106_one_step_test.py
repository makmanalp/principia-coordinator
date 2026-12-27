# Replay of the synthetic one-step test posted by A. Rossi in #general ad1b0106 (conventions of n-5f52419557 §§3-4 and
# n-e870420755 §4). Own code (Sonata), written from the note text and the post. numpy only for the 8x8 correlations.
import itertools, math
from fractions import Fraction as Fr
import numpy as np
RES = (3, 11, 1, 9, 13, 6, 14, 2, 12); OUT = (4, 13, 2, 11, 16, 8, 17, 4, 16)
W = [x/65536 for x in (66044, 66583, 66497, 66370, 66351, 65973, 65080, 66079, 65888)]       # unit 12, row 1
out_of = dict(zip(RES, OUT)); w_of = dict(zip(RES, W))
# independent check of the output table: two steps with clocks 1, 2 of 2^b y' = 3 y + 2^{v2(y)}
for r, o in out_of.items():
    y = r; f = y & -y; y1 = (3*y + f)//2; f1 = y1 & -y1; assert (3*y1 + f1) % 4 == 0 and (3*y1 + f1)//4 == o, r
KEPT = {(0,)*8: 1.0, (1,)*8: 2.0, (1, 1, 1, 1, 0, 0, 0, 0): 4.0}
VERT = [(k & 1, (k >> 1) & 1, (k >> 2) & 1) for k in range(8)]                               # index = i1 + 2 i2 + 4 i3
from functools import lru_cache
@lru_cache(maxsize=None)
def canon(y):
    best = None
    for o in range(8):
        for swap in (0, 1):
            m = (2, 1, 4) if swap else (1, 2, 4)
            yp = [y[o ^ (k1*m[0]) ^ (k2*m[1]) ^ (k3*m[2])] for (k1, k2, k3) in VERT]
            c0 = Fr(sum(yp), 8)
            cs = [Fr(sum(yp[k] for k in range(8) if VERT[k][ax]) - sum(yp[k] for k in range(8) if not VERT[k][ax]), 4) for ax in range(3)]
            rho = [yp[k] - c0 - sum(cs[ax]*(VERT[k][ax] - Fr(1, 2)) for ax in range(3)) for k in range(8)]
            key = tuple((rho[k], yp[k] % 2) for k in range(8))
            cand = (key, -o, -swap)                                 # ties: first old origin, then no interchange
            if best is None or cand > best[0]:
                best = (cand, o, swap, yp, m)
    _, o, swap, yp, m = best
    par = [v % 2 for v in yp]
    alpha = (yp[0] - par[0])//2
    lam = [(yp[1 << ax] - yp[0] - (par[1 << ax] - par[0]))//2 for ax in range(3)]
    z = tuple(yp[k] - 2*(alpha + sum(VERT[k][ax]*lam[ax] for ax in range(3))) for k in range(8))
    # new horizontal axis ax (0 or 1) comes from old axis with mask m[ax]; sign negative when the old origin contains that bit
    axes = []
    for ax in (0, 1):
        old = 0 if m[ax] == 1 else 1
        sign = -1 if (o & m[ax]) else 1
        axes.append((old, sign, lam[ax]))
    return z, axes
def child_value(y, D, h, stats=None):
    mod = 1 << h
    def val(yy):
        z, axes = canon(tuple(yy))
        if z in KEPT:
            addr = tuple((sg*D[old] + lam) % mod for (old, sg, lam) in axes)
            return KEPT[z] + (1.0 if addr == (3, 5) else 0.0), True
        return None, False
    v, direct = val(y)
    if direct: return v, 1, 0, 0
    copies = [tuple(y[:4])*2, tuple(y[4:])*2]
    vals = []; nd = 0
    for c in copies:
        v, d = val(c)
        if d: nd += 1; vals.append(v)
        else: vals.append(2.0**(sum(1 for t in c if t % 2)/8))
    return math.sqrt(vals[0]*vals[1]), 0, 1, nd
def combine4(x, y, z, t):
    return ((x*x + y*y + z*z + t*t)**2 + 4*(x*y + z*t)**2 + 4*(x*z + y*t)**2 + 4*(x*t + y*z)**2)**0.25
def acorr(A):
    F = np.fft.fft2(A); return np.real(np.fft.ifft2(np.abs(F)**2))
def M2122(A):
    mx = A.max()
    if mx == 0: return 0.0
    B = A/mx
    for p in (2, 1, 2, 2): B = acorr(B)**p
    return mx*float(B.sum())**(1/128)
def run(h):
    mod = 1 << h; fineN = 1 << (h + 3)
    legal = []; ndirect = nomit = ncopies_direct = 0
    for u, a, b, v in itertools.product(range(8), repeat=4):
        t = [2*(u + i1*a + i2*b + i3*v) for (i1, i2, i3) in VERT]
        if any((x % 16) not in out_of for x in t): continue
        y = tuple(out_of[x % 16] + 18*(x//16) for x in t)
        wt = 1.0
        for x in t: wt *= w_of[x % 16]
        legal.append((a, b, y, wt))
        _, dd, oo, nd = child_value(y, (0, 0), h); ndirect += dd; nomit += oo; ncopies_direct += nd
    fine = np.zeros((fineN, fineN))
    for (a, b, y, wt) in legal:
        for i in range(mod):
            for j in range(mod):
                val, *_ = child_value(y, (9*i, 9*j), h)
                fine[a + 8*i, b + 8*j] += wt*val
    parent = np.zeros((mod, mod))
    for P in range(mod):
        for Q in range(mod):
            A = np.array([[fine[P + mod*hi, Q + mod*hj] for hj in range(8)] for hi in range(8)])
            if h == 6:
                for size in (4, 2, 1):               # eliminate the highest remaining bit of both coordinates
                    A = np.array([[combine4(A[i, j], A[i + size, j], A[i, j + size], A[i + size, j + size]) for j in range(size)] for i in range(size)])
                parent[P, Q] = A[0, 0]
            else:
                parent[P, Q] = M2122(A)
    return len(legal), ndirect, nomit, ncopies_direct, parent
import sys
for h in ([int(sys.argv[1])] if len(sys.argv) > 1 else (4, 6)):
    nl, nd, no, ncd, parent = run(h)
    mod = 1 << h
    print("h = %d: legal low choices %d (direct %d, omitted %d; direct copies %d of %d); sum of parent values %.8f" % (h, nl, nd, no, ncd, 2*no, parent.sum()), flush=True)
    base = {}
    for P in range(mod):
        for Q in range(mod):
            k = tuple(sorted((min(P % 8, 8 - P % 8), min(Q % 8, 8 - Q % 8))))
            base.setdefault(k, {}).setdefault(round(parent[P, Q], 9), []).append((P, Q))
    for k in sorted(base):
        items = sorted(base[k].items(), key=lambda kv: -len(kv[1]))
        print("   pair %d%d: main value %.12f (%d addresses)%s" % (k[0], k[1], items[0][0], len(items[0][1]), "".join("; %.12f at %s" % (v, ad) for v, ad in items[1:])))
