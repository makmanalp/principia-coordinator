# Replay of the packet maxima in n-5ace30358e §4 (own code, Sonata). stdlib only.
# Tiles (n-60c8b134ba / n-f85e1325ac §2): S = (p=4, M=3, E={0,1}), P = (p=8, M=9, E={0,2,5});
# rows (delta, z) = (b-a, a-2b+c), distinct per tile. Group rows compose as (d,z) <- p_next*(d,z) + M_old*(d_next,z_next).
import sys, math
from math import isqrt
from collections import defaultdict
T = {'S': (4, 3, (0, 1)), 'P': (8, 9, (0, 2, 5))}
R = 729; D = 16384
def tile_rows(t):
    E = T[t][2]
    return sorted({(b-a, a-2*b+c) for a in E for b in E for c in E})
def group(tiles):
    p = 1; M = 1; rows = [(0, 0)]
    for t in tiles:
        pt, Mt, _ = T[t]
        rows = [(pt*d + M*dn, pt*z + M*zn) for (d, z) in rows for (dn, zn) in tile_rows(t)]
        p *= pt; M *= Mt
    return p, M, rows
def ceil4(x):
    r = isqrt(isqrt(x))
    while r**4 < x: r += 1
    return r
def step(tiles, V):
    p, M, rows = group(tiles)
    # rows kept for E = e0 (mod M): need p*e0 = z (mod M); then index = ((p*e0 - z)/M + p*t) mod R for E = e0 + M*t
    by = defaultdict(lambda: defaultdict(int))     # e0 -> (d mod M, c mod R) -> multiplicity
    pinv_ok = math.gcd(p, M) == 1
    pin = pow(p, -1, M)
    for d, z in rows:
        e0 = (z*pin) % M
        c = ((p*e0 - z)//M) % R
        by[e0][(d % M, c)] += 1
    new = [0]*R
    pr = p % R
    for e0 in range(M):
        items = list(by[e0].items())
        if not items: continue
        for t in range(R):
            W = defaultdict(int)
            sh = (pr*t) % R
            for (d, c), m in items:
                W[d] += m*V[(c + sh) % R]
            H = defaultdict(int)
            Wi = list(W.items())
            for d1, w1 in Wi:
                for d2, w2 in Wi:
                    H[(d1+d2) % M] += w1*w2
            val = ceil4(sum(h*h for h in H.values()))
            r = (e0 + M*t) % R
            if val > new[r]: new[r] = val
    return new
def packet(ks):
    tiles = "".join("P"*int(k) + "S" for k in ks)
    groups = [tiles[i:i+3] for i in range(0, len(tiles), 3)]
    V = [D]*R
    for g in reversed(groups): V = step(g, V)
    dates = sum(2 if t == 'P' else 1 for t in tiles)
    return dates, max(V)
if __name__ == "__main__":
    ks = sys.argv[1]
    d, mx = packet(ks); print(ks, "dates", d, "max", mx, flush=True)
