"""Independent replay of the n-5ace30358e Section 4 energy maxima (own code; numpy float64 for speed)."""
import sys, math
import numpy as np
from itertools import product

TILES = {"S": (4, 3, (0, 1)), "P": (8, 9, (0, 2, 5))}
R, D0 = 729, 16384

def rows(tile):
    p, M, E = TILES[tile]
    return sorted({(b - a, a - 2 * b + c) for a, b, c in product(E, repeat=3)})

ROWS = {t: rows(t) for t in TILES}

def compose(group):
    p, M, _ = TILES[group[0]]
    rs = list(ROWS[group[0]])
    for t in group[1:]:
        pn, Mn, _ = TILES[t]
        rs = [(pn * d + M * dn, pn * z + M * zn) for (d, z) in rs for (dn, zn) in ROWS[t]]
        p, M = p * pn, M * Mn
    return p, M, rs

def update(V, p, M, rs):
    newV = np.zeros(R)
    pinv = pow(p, -1, M)
    byc = {}
    for d, z in rs:
        byc.setdefault(z % M, []).append((d, z))
    t = np.arange(R)
    for c, lst in byc.items():
        E0 = (c * pinv) % M
        groups = {}
        for d, z in lst:
            q = (p * E0 - z)
            assert q % M == 0
            groups.setdefault(d % M, []).append(q // M)
        keys = list(groups)
        A = {}
        for a in keys:
            acc = np.zeros(R)
            for q in groups[a]:
                acc += V[(q + p * t) % R]
            A[a] = acc
        H = {}
        for a in keys:
            for b in keys:
                j = (a + b) % M
                H[j] = H.get(j, 0) + A[a] * A[b]
        en = sum(h * h for h in H.values())
        val = np.ceil(en ** 0.25)
        r = (E0 + M * t) % R
        np.maximum.at(newV, r, val)
    return newV

def packet(ks):
    tiles = "".join("P" * k + "S" for k in ks)
    groups = [tiles[i:i + 3] for i in range(0, len(tiles), 3)]
    V = np.full(R, float(D0))
    for g in reversed(groups):
        p, M, rs = compose(g)
        V = update(V, p, M, rs)
    dates = sum(2 * k + 1 for k in ks)
    return dates, V.max()

if __name__ == "__main__":
    claimed = {"32323232": 18731104468283, "23232323": 20624835794965, "32232323": 18842077350004,
               "32322323": 20138393453198, "32323223": 20932555958526, "22323232": 9736560116380,
               "23223232": 8696262928840, "23232232": 9305493112683, "23232322": 9731022595998}
    which = sys.argv[1:] or list(claimed)
    for w in which:
        dates, mx = packet([int(c) for c in w])
        lam = {46: 0.5331, 48: 0.5302}[dates]
        ok = math.log(mx / D0, 3) < 3 * dates * lam / 4
        print(w, dates, int(mx), claimed[w], "rel diff %.2e" % ((mx - claimed[w]) / claimed[w]),
              "log3(max/D)=%.6f bound=%.6f ok=%s" % (math.log(mx / D0, 3), 3 * dates * lam / 4, ok), flush=True)
