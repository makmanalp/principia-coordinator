# Independent computation of M(C) return multipliers "at eight" (four low bits per increment), after
# A. Rossi n-5f52419557 §§3-4 and n-e870420755 §4. Own code and own state selection (Sonata). Floating point, numpy.
import itertools, math, sys, time, pickle
from fractions import Fraction as Fr
import numpy as np
import os
H = int(os.environ.get('ENGINE_H', '4')); MOD = 1 << H; NORM = os.environ.get('ENGINE_NORM', 'quotient')
VERT = [(k & 1, (k >> 1) & 1, (k >> 2) & 1) for k in range(8)]
ROWS = {1: "66044 66583 66497 66370 66351 65973 65080 66079 65888", 3: "65939 66705 66626 66465 66127 66058 65065 65982 65903",
        5: "65868 66625 66742 66380 65855 66264 65290 65973 65870", 7: "66342 66934 67128 66681 65767 66480 66190 65634 65669",
        9: "66362 66987 67145 66640 65783 66413 66204 65612 65679", 10: "65563 65759 65515 64824 66420", 12: "65575 65773 65493 64823 66418"}
ROWS = {k: np.array([int(x) for x in v.split()])/65536 for k, v in ROWS.items()}
UNIT = {"12": dict(s=3, mult=9, m=16, res=(3, 11, 1, 9, 13, 6, 14, 2, 12), out=(4, 13, 2, 11, 16, 8, 17, 4, 16), step=18),
        "2": dict(s=2, mult=3, m=8, res=(5, 1, 2, 6, 4), out=(4, 1, 2, 5, 4), step=6)}
for U in UNIT.values():
    U["idx"] = np.full(U["m"], -1, dtype=np.int64)
    for i, r in enumerate(U["res"]): U["idx"][r] = i
    U["outv"] = np.array(U["out"], dtype=np.int64)
    n = 1 << U["s"]
    g = np.array(list(itertools.product(range(n), repeat=4)), dtype=np.int64)      # (u, a, b, v)
    U["grid"] = g
    U["lin"] = np.stack([2*(g[:, 0] + i1*g[:, 1] + i2*g[:, 2] + i3*g[:, 3]) for (i1, i2, i3) in VERT], axis=1)   # shape (n^4, 8)
# ---------- returns and their units ----------
b0 = Fr(158496250072115, 10**14); a0 = 65 - 41*b0; c0 = 53*b0 - 84
def frac(x): return x - math.floor(x)
def units(u, n):
    bs = [math.floor(u + (j+1)*b0) - math.floor(u + j*b0) for j in range(n)]
    out = []; j = 0
    while j < n:
        k = math.floor(12*frac(u + j*b0))
        if bs[j] == 1: out.append(("12", min(9, 2*k+1))); j += 2
        else: out.append(("2", 10 if k < 6 else 12)); j += 1
    return out
RET = {53: units(a0/2, 53), 41: units(a0 + c0/2, 41)}
# ---------- canonical representatives ----------
_canon = {}
def canon(y):
    r = _canon.get(y)
    if r is not None: return r
    best = None
    for o in range(8):
        for swap in (0, 1):
            m = (2, 1, 4) if swap else (1, 2, 4)
            yp = [y[o ^ (k1*m[0]) ^ (k2*m[1]) ^ (k3*m[2])] for (k1, k2, k3) in VERT]
            tot = sum(yp)
            diffs = [sum(yp[k] for k in range(8) if VERT[k][ax]) - sum(yp[k] for k in range(8) if not VERT[k][ax]) for ax in range(3)]
            key = tuple((8*yp[k] - tot - sum(diffs[ax]*(1 if VERT[k][ax] else -1) for ax in range(3)), yp[k] % 2) for k in range(8))   # 8 x residual
            cand = (key, -o, -swap)
            if best is None or cand > best[0]: best = (cand, o, yp, m)
    _, o, yp, m = best
    par = [v % 2 for v in yp]
    alpha = (yp[0] - par[0])//2
    lam = [(yp[1 << ax] - yp[0] - (par[1 << ax] - par[0]))//2 for ax in range(3)]
    z = tuple(yp[k] - 2*(alpha + sum(VERT[k][ax]*lam[ax] for ax in range(3))) for k in range(8))
    axes = tuple(((0 if m[ax] == 1 else 1), (-1 if (o & m[ax]) else 1), lam[ax]) for ax in (0, 1))
    r = (z, axes); _canon[y] = r
    return r
Z0 = (0,)*8; Z1 = (1,)*8; Z10 = canon((1, 1, 1, 1, 0, 0, 0, 0))[0]
SPECIAL = (Z0, Z1, Z10)
def copies(y): return (tuple(y[:4])*2, tuple(y[4:])*2)
# ---------- children of a state under a unit (independent of the row) ----------
_children = {}
def children(z, kind):
    key = (z, kind); r = _children.get(key)
    if r is not None: return r
    U = UNIT[kind]
    t = U["lin"] + np.array(z, dtype=np.int64)[None, :]
    ri = U["idx"][t % U["m"]]
    legal = np.all(ri >= 0, axis=1)
    t = t[legal]; ri = ri[legal]; g = U["grid"][legal]
    y = U["outv"][ri] + U["step"]*(t // U["m"])
    r = (g[:, 1].copy(), g[:, 2].copy(), ri, [tuple(int(v) for v in row) for row in y])
    _children[key] = r
    return r
# ---------- backward unit step ----------
II, JJ = np.meshgrid(np.arange(MOD), np.arange(MOD), indexing="ij")
def lookup(arr, axes, mult):
    D = ((mult*II) % MOD, (mult*JJ) % MOD)
    (o1, s1, l1), (o2, s2, l2) = axes
    return arr[(s1*D[o1] + l1) % MOD, (s2*D[o2] + l2) % MOD]
def child_grid(y, nxt, mult, stats):
    z, axes = canon(y)
    arr = nxt.get(z)
    if arr is not None: stats[0] += 1; return lookup(arr, axes, mult)
    stats[1] += 1
    c0v, c1v = nxt[Z0][0, 0], nxt[Z1][0, 0]
    vals = []
    for c in copies(y):
        zc, ax = canon(c)
        arr = nxt.get(zc)
        if arr is not None: vals.append(lookup(arr, ax, mult))
        else:
            stats[2] += 1
            odd = sum(1 for v in zc if v % 2)
            vals.append(np.full((MOD, MOD), math.exp((odd*math.log(c1v) + (8 - odd)*math.log(c0v))/8)))
    return np.sqrt(vals[0])*np.sqrt(vals[1])
def mnorm(fine, s):
    n = 1 << s
    A = fine.reshape(n, MOD, n, MOD).transpose(1, 3, 0, 2)          # [P, Q, hi, hj]
    if NORM == 'binary':
        m = n
        while m > 1:
            h2 = m//2
            x = A[:, :, :h2, :h2]; y = A[:, :, h2:m, :h2]; z = A[:, :, :h2, h2:m]; t = A[:, :, h2:m, h2:m]
            mx = np.maximum(np.maximum(x, y), np.maximum(z, t)); safe = np.where(mx > 0, mx, 1.0)
            x, y, z, t = x/safe, y/safe, z/safe, t/safe
            A = safe*((x*x + y*y + z*z + t*t)**2 + 4*(x*y + z*t)**2 + 4*(x*z + y*t)**2 + 4*(x*t + y*z)**2)**0.25
            A = np.where(mx > 0, A, 0.0); m = h2
        return A[:, :, 0, 0]
    mx = A.max(axis=(2, 3)); safe = np.where(mx > 0, mx, 1.0)
    B = A / safe[:, :, None, None]
    for p in (2, 1, 2, 2):
        F = np.fft.fft2(B, axes=(2, 3)); B = np.real(np.fft.ifft2(np.abs(F)**2, axes=(2, 3)))
        B = np.maximum(B, 0.0)
        if p == 2: B = B*B
    return np.where(mx > 0, mx*B.sum(axis=(2, 3))**(1/128), 0.0)
def unit_back(states, nxt, kind, row, stats):
    U = UNIT[kind]; s = U["s"]; n = 1 << s; w = ROWS[row]
    out = {}
    for z in states:
        A, Bv, ri, ys = children(z, kind)
        wt = np.prod(w[ri], axis=1) if len(ys) else np.zeros(0)
        fine = np.zeros((n*MOD, n*MOD))
        for c in range(len(ys)):
            fine[A[c]::n, Bv[c]::n] += wt[c]*child_grid(ys[c], nxt, U["mult"], stats)
        out[z] = mnorm(fine, s)
    return out
def T_return(n, layers, vfinal, stats):
    us = RET[n]; cur = vfinal
    for p in range(len(us) - 1, -1, -1):
        kind, row = us[p]
        cur = unit_back(layers[n][p], cur, kind, row, stats)
    return cur
