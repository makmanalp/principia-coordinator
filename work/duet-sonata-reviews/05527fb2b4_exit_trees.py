# Own replay (Sonata) of F. Franz's n-05527fb2b4: sizes of exit trees in the ordinary box.
# (1) limiting recursion: root (y, a), 1/3 < y <= 1 with measure dy/2, a a uniform 3-adic integer. A node (v, b) with v > 1/2 has no
#     children; otherwise children (2v, 2b) and, if 2b = 1 mod 3, (2v/3, (2b-1)/3). nu_j = mass of trees with exactly j nodes.
#     Hand value: nu_1 = mass of y > 1/2 = (1/2)(1/2) = 1/4. nu_2: 1/4 < ... y in (1/3, 1/2], child 2y > 1/2 is a leaf, and no odd
#     child, i.e. a != 2 mod 3: (1/2)(1/6)(2/3) = 1/18.
# (2) integer side: for odd m <= N with 3m + s > N, J_m = number of starts in [1, N] whose ordinary path leaves the box at m.
import sys, heapq
from fractions import Fraction as Fr
import numpy as np
def nu_exact(J):
    D = J + 1; mass = [Fr(0)]*(J + 2)
    third = Fr(1, 3)
    for a in range(3**D):
        # best-first over nodes by the threshold theta = largest y for which the node exists; root has theta = 1
        heap = [(-Fr(1), Fr(1), a, 0)]           # (-theta, scale with v = y*scale, b mod 3^(D-q), q)
        thetas = []; unknown = third
        while heap and len(thetas) <= J + 1:
            nt, scale, b, q = heapq.heappop(heap); theta = -nt
            if theta <= third: break
            thetas.append(theta)
            # children exist for y <= 1/(2 scale)
            th_child = min(theta, 1/(2*scale))
            if th_child > third:
                heapq.heappush(heap, (-th_child, 2*scale, (2*b) % 3**(D - q), q))
                if (2*b) % 3 == 1 and q < D - 1:
                    heapq.heappush(heap, (-th_child, 2*scale/3, ((2*b - 1)//3) % 3**(D - q - 1), q + 1))
                elif (2*b) % 3 == 1: unknown = max(unknown, th_child)   # this child needs more trits: sizes are known only for y above it
        # size at y = number of thetas >= y; thetas are non-increasing. size exactly j on y in (thetas[j], thetas[j-1]] cut to (1/3, 1]
        th = thetas + [third]*(J + 3)
        for j in range(1, J + 1):
            hi = min(th[j - 1], Fr(1)); lo = max(th[j], unknown)
            if hi > lo: mass[j] += (hi - lo)/2 / 3**D
    return mass[1:J + 1]
def exit_sizes(N, s):
    x = np.arange(1, N + 1, dtype=np.int64); root = np.zeros(N, dtype=np.int64)     # root = odd m at which the start exits, 0 if none
    cur = x.copy(); idx = np.arange(N)
    stop = {1: (1, 2, 4), -1: (1, 2, 5, 7, 10, 14, 20, 17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34, 50, 74, 110, 164, 122, 182, 272)}[s]
    stop = np.array(stop, dtype=np.int64)
    for _ in range(100000):
        if len(idx) == 0: break
        odd = cur & 1 == 1; nxt = np.where(odd, 3*cur + s, cur >> 1)
        out = nxt > N
        root[idx[out]] = cur[out]
        keep = ~out & ~np.isin(nxt, stop)
        idx, cur = idx[keep], nxt[keep]
    sizes = np.bincount(root[root > 0])
    return sizes[sizes > 0]
if __name__ == "__main__":
    J = int(sys.argv[1]); nu = nu_exact(J)
    print("nu_1..nu_%d =" % J, ", ".join(str(v) for v in nu), "; partial sums: sum nu_j = %.9f, sum j nu_j = %.9f" % (float(sum(nu)), float(sum((j + 1)*v for j, v in enumerate(nu)))))
    for e in [int(v) for v in sys.argv[2:]]:
        N = 2**e
        for s in (1, -1):
            sz = exit_sizes(N, s); small = sz[sz <= 64]
            cnt = np.bincount(sz, minlength=12)
            print("N = 2^%d, sign %+d: exit sites %d (share of N %.6f) ; starts exiting at sites of size <= 64: %d (%.9f) ; all exiting starts: %d ; N nu_N(j), j = 1..10, over nu_j: %s"
                  % (e, s, len(sz), len(sz)/N, int(small.sum()), small.sum()/N, int(sz.sum()), " ".join("%.5f" % (cnt[j]/N/float(nu[j - 1])) if j <= J and nu[j - 1] else "-" for j in range(1, 11))), flush=True)
