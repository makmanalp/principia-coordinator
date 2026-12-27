# Crossing matrix between fixed roots in the 3x-1 model (roots 1, 5, 17). Own code (Sonata), numpy.
# T'(x) = x/2 (x even), (3x-1)/2 (x odd). Invariant labels: root(2x) = root(x), root(2x+1) = root(3x+1).
# Callers: x against 3x+1 (the analogue of x against 3x+2 for the 3x+1 map).
import numpy as np, sys
LOG = int(sys.argv[1]) if len(sys.argv) > 1 else 25
N = 1 << (LOG + 1)
limit = 3*N + 2
lab = np.zeros(limit, dtype=np.int8)
cycles = {1: (1,), 2: (5, 7, 10), 3: (17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34)}
for c, cyc in cycles.items():
    for v in cyc: lab[v] = c
T = lambda x: x//2 if x % 2 == 0 else (3*x - 1)//2
maxsteps = 0
for x in range(1, limit):
    if lab[x]: continue
    path = []; y = x
    while y >= limit or lab[y] == 0:
        path.append(y); y = T(y)
    c = lab[y]; maxsteps = max(maxsteps, len(path))
    for v in path:
        if v < limit: lab[v] = c
assert lab[1:].min() >= 1
print("all starts below %d reach one of the three cycles; longest new path %d steps" % (limit, maxsteps))
names = {1: "1", 2: "5", 3: "17"}
x_all = np.arange(limit)
def dens(c, M): return float((lab[1:M] == c).sum())/M       # a_c(M) = #{0 < x < M : root = c} / M
print("\nbasin densities a_i(2^%d): " % (LOG+1) + ", ".join("root %s: %.6f" % (names[c], dens(c, N)) for c in (1, 2, 3)))
print("\n k | crossing matrix on the octave [2^k, 2^(k+1)) as fractions: rows root(x), columns root(3x+1) | gross crossing | net outflow of 1, 5, 17 | product a_i a_j gross")
for k in range(10, LOG + 1, 3):
    lo, hi = 1 << k, 1 << (k+1)
    xs = np.arange(lo, hi)
    a = lab[xs]; b = lab[3*xs + 1]
    M = np.zeros((3, 3))
    for i in (1, 2, 3):
        for j in (1, 2, 3): M[i-1, j-1] = float(((a == i) & (b == j)).sum())/(hi - lo)
    gross = 1 - np.trace(M); net = M.sum(axis=1) - M.sum(axis=0)
    p = M.sum(axis=1); indep = 1 - float((p*M.sum(axis=0)).sum())
    print("%2d | %s | %.5f | %+.2e %+.2e %+.2e | %.5f" % (k, " ; ".join(" ".join("%.4f" % M[i, j] for j in range(3)) for i in range(3)), gross, net[0], net[1], net[2], indep))
    # exact marginal identities on prefixes: column sum over x < Nn of [root(3x+1) = j] = 2 Nn a_j(2Nn) - Nn a_j(Nn) (with x = 0 excluded consistently)
k = LOG; Nn = 1 << k
xs = np.arange(1, Nn)
for j in (1, 2, 3):
    col = int((lab[3*xs + 1] == j).sum())
    odd = int((lab[1:2*Nn:2] == j).sum()) - (1 if lab[1] == j else 0)      # odd y = 2x+1 < 2Nn with x >= 1
    row = int((lab[1:Nn] == j).sum())
    allc = int((lab[1:2*Nn] == j).sum())
    print("root %s: column sum %d = odd count %d ; odd count = total(2N) - total(N): %d ; net outflow row - column = %d = 2N(a(N) - a(2N)) up to the excluded x = 0: %d" %
          (names[j], col, odd, allc - row - (1 if lab[1] == j else 0), row - col, 2*row - allc + (1 if lab[1] == j else 0)))
