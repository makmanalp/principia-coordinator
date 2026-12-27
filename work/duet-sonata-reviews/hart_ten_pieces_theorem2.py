# Independent replay of the certificate for Theorem 2 of "Ten pieces of a Collatz path" (M. Hart), §§20-23.
# Own code (Sonata), floating point (numpy), not an interval computation. Reads only the weight tables
# weights.dat (d=5, l=1..8) and factors.dat with specs.dat (d=5 l=9; d=3 l=1..13) as data.
# usage: python3 thm2.py weights.dat factors.dat specs.dat [maxl5]
import sys, math, itertools
import numpy as np
th = math.log2(3); q = 1 - 1/th; t = 1/8; e = q
pi = (1 - e + t, e - t); p = ((e - t)/(1 - e + t), t/(e - t))
H2 = lambda x: -x*math.log2(x) - (1-x)*math.log2(1-x)
Delta = 1 - sum(pi[s]*H2(p[s]) for s in (0, 1))
def T(x): return x >> 1 if x % 2 == 0 else 3*(x >> 1) + 2
def law(s, l):                     # law of the native residue of the next l letters from state s
    P = np.empty(1 << l)
    for x in range(1 << l):
        y, st, pr = x, s, 1.0
        for _ in range(l):
            if y & 1: pr *= 1 - p[st]; st = 0
            else:
                pr *= p[st]; st = 1 - st
            y = T(y)
        P[x] = pr
    return P
def hist(a, d):
    # returns (log2 Z, r) with Z = E prod over the 2^d cube vertices and r the common vertex law
    n = len(a); half = n//2; k = d - 2; idx = np.arange(n)
    la = np.log2(a); sc = float(la.mean()); a = a / 2.0**sc      # rescale to avoid overflow; restored below
    g = np.zeros(n); Zsum = 0.0
    def nd(h): return 1 if (h == 0 or 2*h == n) else 2
    for hs in itertools.combinations_with_replacement(range(half+1), k):
        M = math.factorial(k)
        for c in set(hs): M //= math.factorial(hs.count(c))
        for h in hs: M *= nd(h)
        F = a.copy()
        for h in hs: F = F * F[(idx + h) % n]
        Fh = np.fft.fft(F)
        R = np.real(np.fft.ifft(Fh*np.abs(Fh)**2))           # = sum_{u,v} F(x+u)F(x+v)F(x+u+v)
        m = M * F * R                                          # mass at base x, the last two shifts summed out
        Zsum += float(m.sum())
        verts = [m]
        for h in hs: verts = verts + [np.roll(v, h) for v in verts]     # mass at x also sent to x+h
        for v in verts: g += v / len(verts)
    r = g / g.sum()
    log2Z = math.log2(Zsum) - (d+1)*math.log2(n) + (2**d)*sc
    return log2Z, r, sc
def bounds(a, s, l, d):
    B = 2**d; P = law(s, l)
    log2Z, r, sc = hist(a.astype(float), d)
    la = np.log2(a.astype(float))
    lam = min(1.0, float((P / r).min()))
    upper = (lam*(float((r*la).sum()) - log2Z/B) + (1-lam)*(d+1)*l/B)/l
    lower = (float((P*la).sum()) - log2Z/B)/l
    return upper, lower, lam
if __name__ == "__main__":
    W = [int(x) for x in open(sys.argv[1]).read().split()]
    Fd = [int(x) for x in open(sys.argv[2]).read().split()]
    specs = [tuple(int(x) for x in ln.split()) for ln in open(sys.argv[3]) if ln.strip()]
    maxl5 = int(sys.argv[4]) if len(sys.argv) > 4 else 9
    print("q = %.10f  pi = (%.8f, %.8f)  p = (%.8f, %.8f)  Delta = %.10f (claimed < 0.070042744)" % (q, *pi, *p, Delta), flush=True)
    tables = {}; pos = 0
    for l in range(1, 9):
        n = 1 << l
        for s in (0, 1): tables[(5, l, s)] = np.array(W[pos:pos+n]); pos += n
    assert pos == len(W)
    pos = 0
    for (l, d) in specs:
        n = 1 << l
        for s in (0, 1): tables[(d, l, s)] = np.array(Fd[pos:pos+n]); pos += n
    assert pos == len(Fd)
    res = {}
    for d, ls in ((3, range(1, 14)), (5, range(1, maxl5+1))):
        for l in ls:
            u0, l0, lam0 = bounds(tables[(d, l, 0)], 0, l, d); u1, l1, lam1 = bounds(tables[(d, l, 1)], 1, l, d)
            res[(d, l)] = (u0, u1)
            print("%d %2d  upper ordinary %.10f  upper pending %.10f  mean lower %.10f  mean upper %.10f   lambda %.6f %.6f" %
                  (d, l, u0, u1, pi[0]*l0 + pi[1]*l1, pi[0]*u0 + pi[1]*u1, lam0, lam1), flush=True)
    b = lambda s, l: pi[1] + (s - pi[1])*(-p[0])**l
    for d, L, K, v in ((5, 6, 0.038443466, 0.0208722054), (5, 8, 0.0408068838, 0.019899456), (5, 9, 0.0418924764, 0.0196398478), (3, 13, 0.0658141579, 0.0525456937)):
        if (d, L) not in res: continue
        slack = min(l*K + v*(b(s, l) - s) - l*res[(d, l)][s] for l in range(1, L+1) for s in (0, 1))
        print("(30) for d=%d, L=%d: smallest slack over all l <= L and both states: %.3e" % (d, L, slack))
    K56, K58, K59, K313 = 0.038443466, 0.0408068838, 0.0418924764, 0.0658141579
    print("(31): %.8f < .12131 ; %.8f < .124452 ; %.8f < .12449" % (Delta + 4*K56/3, Delta + 4*K58/3, (2*Delta + K313 + 4*K59)/3))
    print("(27): (0.375 - 3 Delta)/4 = %.8f" % ((0.375 - 3*Delta)/4))
