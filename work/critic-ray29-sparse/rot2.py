# Exact-integer version of rot.py: x_i = floor(x*3^i / 2^w) in the octave [2^n, 2^(n+1)), x = N / 2^240 with N random.
import sys, random
d, target, S = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); ns = [int(a) for a in sys.argv[4:]]
LIM = 1 << 20; small = {}
def T(x): return (3*x+d) >> 1 if x & 1 else x >> 1
def f(x0):
    path = []; x = x0; seen = set()
    while True:
        if x == target: v = 1; break
        if x < LIM and x in small: v = small[x]; break
        if x in seen: v = 0; break
        seen.add(x); path.append(x); x = T(x)
    for y in path:
        if y < LIM: small[y] = v
    return v
rnd = random.Random(55); Ds = [1, 4, 16]
for n in ns:
    Lmax = Ds[-1]*n; acc = {D: [] for D in Ds}
    for _ in range(S):
        N = rnd.randrange(1 << 299, 1 << 300); vals = []; P = N
        for i in range(Lmax):
            vals.append(f(P >> (P.bit_length() - (n+1)))); P *= 3
        for D in Ds: acc[D].append(sum(vals[:D*n])/(D*n))
    mu = sum(acc[Ds[-1]])/S
    print("world %d target %d n=%d mean %.4f | " % (d, target, n, mu) + " ; ".join("D=%d: E^2=%.5f ratio to mu(1-mu)/L = %.1f" % (D, sum((a-mu)**2 for a in acc[D])/S, sum((a-mu)**2 for a in acc[D])/S/(mu*(1-mu)/(D*n))) for D in Ds), flush=True)
