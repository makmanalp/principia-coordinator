"""Recompute H0 rows of n-e8bbe4d46f sec. 2 from the R3/R4 bounds (own code, floats)."""
import math
a, b = -1.5097597958309, 2.8822958129739
K = 8.92120878454e-18; logE, logG_R = 21.5707, 2.88392
L12 = 7*math.log(12)
def eta(n): return 0.94/math.sqrt(n) if n <= 2.36e15 else 1.93378e-8
def logd(n): return n*(1+eta(n))
def logl(n): return logd(n) + L12 + math.log(K) + (n-26)*a          # l+_n
def logRq(n): return math.log(n*(2*n-1)) + logE + logG_R
def logQ(n): return logd(n) + L12 + n*b                                # Q+_n (r = r*)
def lam(N): return -(math.log(10) + logl(N-1) + logRq(N))
def V(N): return (math.log(2) + logQ(N))/lam(N)
for nu, N0 in ((9, 1259), (8, 6006), (7.7, 58807), (7.65, 279691)):
    # sup over N >= N0 by sampling geometrically up to 1e18
    Ns = sorted(set([N0] + [int(N0*1.01**k) for k in range(1, 4000) if N0*1.01**k < 1e18]))
    sup = max(V(N) for N in Ns)
    # first N where V(N) <= nu holds for all sampled larger N
    print('nu=%-5s N0=%-7d log10 H0 = lambda_N0/ln10 = %.1f | sup V over N>=N0 (sampled) = %.5f <= nu: %s | V(N0-5%%) = %.5f' % (
        nu, N0, lam(N0)/math.log(10), sup, sup <= nu, V(int(N0*0.95))))
