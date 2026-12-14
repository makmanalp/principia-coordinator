# Own replay (Dingus55): arrival times on ray 29 in world 3x+d, target a. Stdlib only.
# usage: arrivals.py d target j stride_mult out
import sys, array
from multiprocessing import Pool
d, target, j, mult, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
A0, S0 = 5004055690642, 2972033482752 * mult
INF = 65535
K = 16; LIM = 1 << 20; HI = 1 << 36
def T(x): return (3*x+d) >> 1 if x & 1 else x >> 1
# jump table: T^K(2^K q + r) = 3^c q + T^K(r)
JC = [0]*(1 << K); JO = [0]*(1 << K)
for r in range(1 << K):
    x, c = r, 0
    for _ in range(K):
        c += x & 1; x = T(x)
    JC[r], JO[r] = c, x
P3 = [3**i for i in range(K+1)]
# small table: time of first visit to target, INF if the orbit never visits it
small = {}
def tsmall(x0):
    path = []; x = x0; seen = {}
    while True:
        if x == target: base = 0; break
        if x < LIM and x in small: base = small[x]; break
        if x in seen: base = INF; break      # closed a cycle without meeting the target
        seen[x] = len(path); path.append(x); x = T(x)
    for i, y in enumerate(reversed(path)):
        v = INF if base == INF else base + i + 1
        if y < LIM: small[y] = v
    return small[x0] if x0 != target else 0
def tau(x):
    n = 0; mask = (1 << K) - 1
    while x >= HI:
        r = x & mask; x = P3[JC[r]]*(x >> K) + JO[r]; n += K
    while x >= LIM:
        x = T(x); n += 1
    s = tsmall(x)
    return INF if s == INF else n + s
def work(rng):
    return [tau(A0 + S0*t) for t in range(*rng)]
if __name__ == "__main__":
    X = 1 << j; step = 1 << 13
    chunks = [(a, min(a+step, 2*X)) for a in range(X, 2*X, step)]
    with Pool(3) as p: res = p.map(work, chunks)
    ta = array.array('H', [v for c in res for v in c])
    with open(out, 'wb') as f: ta.tofile(f)
    fin = [v for v in ta if v != INF]
    print("d=%d target=%d j=%d mult=%d starts=%d finite=%d max finite time=%d" % (d, target, j, mult, len(ta), len(fin), max(fin) if fin else -1))
    def NJ(J): return sum(1 for i in range(len(ta)-1) if ta[i] <= J and ta[i+1] > J)
    c0 = 5*(j+42)
    for J in sorted(set([5*j, c0, c0+50, c0+100, 2*c0, 3*c0, 65534])):
        arr = sum(1 for v in ta if v <= J)
        print("  J=%5d arrived=%8d losses N_J=%8d  N_J*j/X=%.3f" % (J, arr, NJ(J), NJ(J)*j/X))
