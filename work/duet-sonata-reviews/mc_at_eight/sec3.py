# The three rows W, V, W+ of n-e870420755 §§3-4 (cutoffs above six): unit weights, restricted 12-units (input residues 3 and
# 11 mod 16 removed) except at offsets 0 and 12, and also 24 for W+. Own code (Sonata), on top of engine.py. Floating point.
import os, sys, math, time, itertools
os.environ["ENGINE_H"] = "4"; os.environ["ENGINE_NORM"] = "quotient"
sys.path.insert(0, '.')
import numpy as np, engine as E
from fractions import Fraction as Fr
# restricted unit and unit-weight rows
U = dict(s=3, mult=9, m=16, res=(1, 9, 13, 6, 14, 2, 12), out=(2, 11, 16, 8, 17, 4, 16), step=18)
U["idx"] = np.full(16, -1, dtype=np.int64)
for i, r in enumerate(U["res"]): U["idx"][r] = i
U["outv"] = np.array(U["out"], dtype=np.int64); U["grid"] = E.UNIT["12"]["grid"]; U["lin"] = E.UNIT["12"]["lin"]
E.UNIT["12r"] = U
E.ROWS["u12"] = np.ones(9); E.ROWS["u12r"] = np.ones(7); E.ROWS["u2"] = np.ones(5)
def units3(u, n, free):
    bs = [math.floor(u + (j+1)*E.b0) - math.floor(u + j*E.b0) for j in range(n)]
    out = []; j = 0; starts = []
    while j < n:
        starts.append(j)
        if bs[j] == 1:
            out.append(("12", "u12") if j in free else ("12r", "u12r")); j += 2
        else: out.append(("2", "u2")); j += 1
    assert all(f in starts and bs[f] == 1 for f in free), (free, starts)
    return out
a0, c0 = E.a0, E.c0
E.RET = {"W": units3(a0/2, 53, {0, 12}), "W+": units3(a0/2, 53, {0, 12, 24}), "V": units3(a0 + c0/2, 41, {0, 12})}
print("units: W %d (restricted %d), W+ %d (restricted %d), V %d (restricted %d)" % tuple(x for n in ("W", "W+", "V") for x in (len(E.RET[n]), sum(1 for k, _ in E.RET[n] if k == "12r"))), flush=True)
# ---- L column with unit weights: parity column (even, odd) = (1000000, 1196040) ----
def parity_out(kind):
    Uu = E.UNIT[kind]; return [(r % 2, o % 2) for r, o in zip(Uu["res"], Uu["out"])]
def Lback(us, col):
    c = [Fr(col[0]), Fr(col[1])]
    for kind, row in reversed(us):
        new = [Fr(0), Fr(0)]
        for (pin, pout) in parity_out(kind): new[pin] += c[pout]
        c = new
    return c
Lm = {}
for n, (m, e) in (("W", (33739800000, 20)), ("V", (27087100000, 8)), ("W+", (20047500000, 21))):
    col = (1000000, 1196040); c = Lback(E.RET[n], col); r = max(c[0]/col[0], c[1]/col[1]); Lm[n] = math.log(r)/math.log(3)
    print("L multiplier %s: 2^%.6f (note: %d * 2^%d = 2^%.6f), holds: %s" % (n, math.log2(r), m, e, math.log2(m) + e, r <= m * 2**e), flush=True)
# ---- selection: threshold 2^-14, every 53 as W+, every 41 as V ----
thr = 2.0**-14
seq = ["W+", "W+", "V", "W+", "W+", "W+", "W+", "W+", "W+", "V", "W+", "W+"]
mass = {}; seeds = set()
for cs in itertools.product((0, 1), repeat=4):
    z = E.canon(tuple((cs[0] + cs[1]*i1 + cs[2]*i2 + cs[3]*i3) % 2 for (i1, i2, i3) in E.VERT))[0]
    mass[z] = mass.get(z, 0.0) + 1/16; seeds.add(z)
S = {n: [set() for _ in E.RET[n]] for n in ("W+", "V")}; enc = set(seeds)
for ri, n in enumerate(seq):
    for p, (kind, row) in enumerate(E.RET[n]):
        kept = {z: m for z, m in mass.items() if m >= thr or z in E.SPECIAL}
        for z in E.SPECIAL: kept.setdefault(z, 0.0)
        for z, m in mass.items():
            if z in kept: continue
            cnt = [0, 0, 0]
            for k in range(4): cnt[(z[k] % 2) + (z[k+4] % 2)] += 1
            kept[E.Z0] += m*cnt[0]/4; kept[E.Z10] += m*cnt[1]/4; kept[E.Z1] += m*cnt[2]/4
        if ri >= 3: S[n][p] |= set(kept)
        enc |= set(kept); new = {}
        for z, m in kept.items():
            if m == 0.0: continue
            for y in E.children(z, kind)[3]:
                zc = E.canon(y)[0]; new[zc] = new.get(zc, 0.0) + m
        tot = sum(new.values()); mass = {z: m/tot for z, m in new.items()}; enc |= set(mass)
cop = set()
for z in enc:
    for c in E.copies(z): cop.add(E.canon(c)[0])
shared0 = S["W+"][0] | S["V"][0] | seeds
layers = {}
for n in ("W+", "V"):
    layers[n] = []
    for p in range(len(E.RET[n])):
        base = set(shared0) if p == 0 else (S["W+"][p] | S["V"][p] if p <= 21 else set(S[n][p]))
        layers[n].append(sorted(base | set(E.SPECIAL) | cop))
layers["W"] = layers["W+"]
init = layers["W+"][0]
trans = sum(len(E.children(z, E.RET[n][p][0])[3]) for n in ("W+", "V") for p in range(len(E.RET[n])) for z in layers[n][p])
print("selection at 2^-14: initial states %d, largest layer %d, transitions for W+ and V %d (note: 285, 473, 298690)" % (len(init), max(len(l) for n in ("W+", "V") for l in layers[n]), trans), flush=True)
# ---- backward comparison ----
st = [0, 0, 0]; ones = {z: np.ones((16, 16)) for z in init}
T1 = E.T_return("W", layers, ones, st)
v = {z: np.maximum(2.0**-50, 2.0**-136 * a) for z, a in T1.items()}
ref = {"W": (33859000000, 82, 73.8056), "V": (30735800000, 56, 57.3133), "W+": (28514800000, 83, 74.2801)}
for n in ("W", "V", "W+"):
    Tv = E.T_return(n, layers, v, [0, 0, 0]); ratio = max(float((Tv[z]/v[z]).max()) for z in init)
    m, e, lg = ref[n]
    print("M(C) %s: max ratio 2^%.6f, log3 %.5f ; note: %d * 2^%d = 2^%.6f (log3 %.4f) ; mine <= note's: %s" % (n, math.log2(ratio), math.log(ratio)/math.log(3), m, e, math.log2(m) + e, lg, ratio <= m * 2.0**e), flush=True)
