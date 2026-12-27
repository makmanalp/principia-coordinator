"""Replay of the fa4104d8 finite check: backward (d, r) sweep with N_{Z/2^b} by sections and the stated rounding
recipe; reports the maximum k (bound = 2^{k/256}) after a 359 (L) and a 306 (S) clock return."""
import sys, time, math
import numpy as np
sys.path.insert(0, ".")
from nnorm import ceil_log1024, mesh

D = int(sys.argv[1]) if len(sys.argv) > 1 else 2162688
NEG = -(1 << 30)
ONE = 1 << 16
MJ = [mesh(j) for j in range(41)]

def tab1(make):
    t = [ceil_log1024(make(MJ[j]), len(make(1))) for j in range(41)]
    return np.array(t + [t[-1]], dtype=np.int64)

def tab2(make):
    t = np.zeros((42, 42), dtype=np.int64)
    for j1 in range(41):
        for j2 in range(41):
            t[j1, j2] = ceil_log1024(make(MJ[j1], MJ[j2]), 4)
    t[41, :] = t[40, :]; t[:, 41] = t[:, 40]
    return t

t0 = time.time()
TC = tab1(lambda x: [ONE, x])
TA1 = tab1(lambda x: [ONE, x, 0, 0])
TA2 = tab1(lambda x: [ONE, 0, x, 0])
TB2 = tab2(lambda x, y: [ONE, x, 0, y])
TB1 = tab2(lambda x, y: [ONE, 0, x, y])
print("tables %.0fs" % (time.time() - t0), "TC0..2", TC[:3], "TA1", TA1[:3], "TA2", TA2[:3], flush=True)

def inc1(T, dl):
    dl = np.minimum(dl, 1280)
    j, a = dl // 32, dl % 32
    num = 32 * T[j] + a * (T[j + 1] - T[j])
    return -((-num) // 128)

def inc2(T, d1, d2):
    d1 = np.minimum(d1, 1280); d2 = np.minimum(d2, 1280)
    j1, a1, j2, a2 = d1 // 32, d1 % 32, d2 // 32, d2 % 32
    num = ((32 - a1) * (32 - a2) * T[j1, j2] + a1 * (32 - a2) * T[j1 + 1, j2]
           + (32 - a1) * a2 * T[j1, j2 + 1] + a1 * a2 * T[j1 + 1, j2 + 1])
    return -((-num) // 4096)

def clocks(ch):
    r, n = (0, 359) if ch == "L" else (1, 306)
    return [(1054 * (i + 1) + r) // 665 - (1054 * i + r) // 665 for i in range(n)]

NS = 8 * (D + 1)
SENT = NS  # sentinel slot
dd = np.repeat(np.arange(D + 1, dtype=np.int64), 8)
rr = np.tile(np.arange(8, dtype=np.int64), D + 1)
valid = (dd >= 1) & (rr >= 1) & ((rr + dd) % 8 != 0)

def children(b):
    def a(t): return t & (-t)
    nu = 3 * rr + a(rr); nv = 3 * (rr + dd) + a(rr + dd)
    ok = valid & (nu % (1 << b) == 0) & (nv % (1 << b) == 0)
    u = nu >> b; v = nv >> b; e = v - u
    ok &= (e >= 1) & (e <= D)
    ch = []
    for i in range(1 << b):
        rp = (u + 3 * (1 << (3 - b)) * i) % 8
        idx = np.where(ok, e * 8 + rp, SENT).astype(np.int32)
        ch.append(idx)
    return ch

t0 = time.time()
CH = {1: children(1), 2: children(2)}
print("children %.0fs" % (time.time() - t0), flush=True)
del dd, rr

def step(k, b):
    ext = np.append(k, np.int32(NEG))
    vals = np.stack([ext[c] for c in CH[b]])  # (2^b, NS)
    pos = vals > NEG // 2
    cnt = pos.sum(0)
    kmax = vals.max(0)
    new = np.full(NS, NEG, dtype=np.int32)
    m1 = cnt == 1
    new[m1] = kmax[m1]
    if b == 1:
        m = cnt == 2
        dl = kmax[m] - vals[:, m].min(0)
        new[m] = kmax[m] + inc1(TC, dl)
    else:
        m4 = cnt == 4
        new[m4] = kmax[m4] + 219
        p = vals.argmax(0)
        rot = np.stack([vals[(p + s) % 4, np.arange(NS)] for s in range(4)])  # rot[0] = max
        rpos = rot > NEG // 2
        m2 = cnt == 2
        adj = m2 & (rpos[1] | rpos[3]); opp = m2 & rpos[2]
        for msk, T in ((adj, TA1), (opp, TA2)):
            if msk.any():
                other = np.where(rpos[1, msk], rot[1, msk], np.where(rpos[3, msk], rot[3, msk], rot[2, msk]))
                new[msk] = kmax[msk] + inc1(T, kmax[msk] - other)
        m3 = cnt == 3
        z2 = m3 & ~rpos[2]; z1 = m3 & ~rpos[1]; z3 = m3 & ~rpos[3]
        if z2.any():
            new[z2] = kmax[z2] + inc2(TB2, kmax[z2] - rot[1, z2], kmax[z2] - rot[3, z2])
        if z1.any():
            new[z1] = kmax[z1] + inc2(TB1, kmax[z1] - rot[2, z1], kmax[z1] - rot[3, z1])
        if z3.any():
            new[z3] = kmax[z3] + inc2(TB1, kmax[z3] - rot[2, z3], kmax[z3] - rot[1, z3])
    new[~valid] = NEG
    return new

for ch in sys.argv[2:] or ["L", "S"]:
    t0 = time.time()
    k = np.where(valid, 0, NEG).astype(np.int32)
    cl = clocks(ch)
    for b in reversed(cl):
        k = step(k, b)
    i = int(k.argmax())
    n = len(cl)
    print(ch, "clocks", n, "max k", int(k[i]), "at (d,r)=", (i // 8, i % 8),
          "log3N/n=%.6f" % (k[i] / 256 / math.log2(3) / n), "%.0fs" % (time.time() - t0), flush=True)
