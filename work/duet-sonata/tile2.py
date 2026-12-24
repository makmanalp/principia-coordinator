# Tile test, part 2 (own code, Sonata): h_k at nu-distributed sample points, k = 0..KMAX.
import math, random, sys, pickle
import tile
from tile import YMAX, H, NG
g = pickle.load(open("g.pkl", "rb"))
def G(z):
    if z <= 0: return 0.0
    while z < 0.5: z *= 2          # exact: g(y) = g(2y) for y <= 1/2
    if z >= YMAX: return g[-1]*(YMAX/z)**2
    t = z/H; i = int(t); f = t - i
    return g[i]*(1-f) + g[i+1]*f
ZCUT = 48.0
def h(y, r, k):
    if k == 0: return G(y)
    m = r % 3
    if m == 0: return 0.0
    a = 2 if m == 1 else 1           # need 2^a r = 1 mod 3
    mod = 3**(k-1); s = 0.0; last = 0.0; big = 0
    while True:
        z = ((1 << a)*y - 1)/3
        if z > 0:
            last = h(z, (((1 << a)*r - 1)//3) % mod, k-1); s += last
            if z > ZCUT:
                big += 1
                if big >= 2: s += last/15.0; break
        a += 2
        if a > 200: break
    return s
if __name__ == "__main__":
    N = int(sys.argv[1]); KMAX = int(sys.argv[2]); seed = int(sys.argv[3])
    rnd = random.Random(seed); rows = []
    for _ in range(N):
        gaps = []
        for j in range(90):
            a = 1
            while rnd.random() < 0.5: a += 1
            gaps.append(a)
        y = 0.0
        for a in reversed(gaps): y = (1 + 3*y)/(1 << a)
        M = 3**KMAX; x = 0; S = 0; p3 = 1
        for j in range(KMAX):
            S += gaps[j]; x = (x + p3*pow(pow(2, S, M), -1, M)) % M; p3 *= 3
        rows.append([h(y, x % 3**k, k) for k in range(KMAX+1)])
    pickle.dump(rows, open("tile2_%d.pkl" % seed, "wb"))
    for k in range(KMAX+1):
        v = sorted(r[k] for r in rows); n = len(v); mean = sum(v)/n
        sd = math.sqrt(sum((t-mean)**2 for t in v)/n)
        print("k=%d  mean=%.4f  sd=%.4f  sd/mean=%.3f  quantiles 5/25/50/75/95%%: %.3f %.3f %.3f %.3f %.3f" % (k, mean, sd, sd/mean, v[n//20], v[n//4], v[n//2], v[3*n//4], v[19*n//20]), flush=True)
