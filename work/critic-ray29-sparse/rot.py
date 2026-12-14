# Numeric look at the rotation estimate (2) of n-f7f5bd8a21 for the label "visits 5" (world 1) and "reaches 1" (world 5).
import sys, math, random
d, target, n = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
LIM = 1 << 20; INF = -1; small = {}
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
theta = math.log2(3); rnd = random.Random(5)
Ds = [1, 2, 4, 8, 16, 32]; Lmax = Ds[-1]*n; S = 400
acc = {D: [] for D in Ds}; mean = 0.0
for _ in range(S):
    t = rnd.random(); vals = [f(int(2.0**(n + ((t + i*theta) % 1.0)))) for i in range(Lmax)]
    mean += vals[0]
    for D in Ds: acc[D].append(sum(vals[:D*n])/(D*n))
mu = sum(acc[Ds[-1]])/S
print("world %d target %d n=%d: octave mean (from the longest averages) %.4f" % (d, target, n, mu))
for D in Ds:
    var = sum((a-mu)**2 for a in acc[D])/S
    print("  D=%2d L=%4d  E^2 = mean (A_L F - mu)^2 = %.6f   independent baseline mu(1-mu)/L = %.6f   ratio %.2f   paper shape log(eD)^1.5/D^0.5 = %.3f" % (D, D*n, var, mu*(1-mu)/(D*n), var/(mu*(1-mu)/(D*n)), math.log(math.e*D)**1.5/D**0.5))
