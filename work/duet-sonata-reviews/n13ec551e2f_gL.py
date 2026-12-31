# Own check (Sonata) of g_L in n-13ec551e2f / part m-e086434bbda0.
# Exponent words a_1..a_m (a_i >= 1) whose partial sums S_j stay in the strip {c_j, ..., c_j + L - 1}, c_j = floor(j*theta), theta = log2 3.
# Transfer: from offset r at step j to offset r' at step j+1 is allowed iff d_j + r' - r >= 1, d_j = c_(j+1) - c_j in {1, 2}.
# g_L = growth rate of the matrix product along the word d.  Three independent estimates:
#  (a) the periodic approximants: spectral radius^(1/q) of the product over one period of slope p/q, for convergents p/q of theta;
#  (b) the true word (d_j from exact big integers 3^j), log-norm / m at m = 190537;
#  (c) brute-force count of words for small m (no matrices), to validate the transfer rule.
import math, itertools
def mats(L):
    M = {}
    for d in (1, 2):
        M[d] = [[1.0 if d + rp - r >= 1 else 0.0 for rp in range(L)] for r in range(L)]
    return M
def mul(A, B):
    n = len(A)
    return [[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
def growth_periodic(L, p, q):
    M = mats(L); P = [[1.0 if i == j else 0.0 for j in range(L)] for i in range(L)]; lg = 0.0
    for j in range(q):
        d = ((j + 1)*p)//q - (j*p)//q
        P = mul(P, M[d]); s = max(max(r) for r in P); P = [[x/s for x in r] for r in P]; lg += math.log(s)
    v = [1.0]*L
    for _ in range(200):
        w = [sum(P[i][k]*v[k] for k in range(L)) for i in range(L)]; s = max(w); v = [x/s for x in w]
    return math.exp((lg + math.log(s))/q)
conv = [(1054, 665), (24727, 15601), (50508, 31867), (125743, 79335), (301994, 190537)]
for p, q in conv: assert abs(p/q - math.log2(3)) < 1/q**2
sig = math.log2(3)
print("closed form for L = 2: 3^(2-s) 2^(2s-3) = %.10f" % (3**(2 - sig) * 2**(2*sig - 3)))
for L in (2, 3, 4, 5):
    vals = [growth_periodic(L, p, q) for p, q in conv]
    print("L = %d: (a) periodic approximants q = 665 .. 190537: %s ; 2 log3 g - 1 = %.4f" % (L, " ".join("%.10f" % v for v in vals), 2*math.log(vals[-1])/math.log(3) - 1))
# (b) the true word from exact integers
m = 190537; ds = []; t = 1; c = 0
for j in range(m):
    t *= 3; c2 = t.bit_length() - 1; ds.append(c2 - c); c = c2
assert set(ds) == {1, 2}
for L in (2, 3, 4, 5):
    M = mats(L); v = [1.0] + [0.0]*(L - 1); lg = 0.0          # start at offset 0 (S_0 = 0 = c_0)
    for d in ds:
        v = [sum(v[i]*M[d][i][j] for i in range(L)) for j in range(L)]; s = max(v); v = [x/s for x in v]; lg += math.log(s)
    print("L = %d: (b) true word, m = %d: exp(log count / m) = %.6f" % (L, m, math.exp(lg/m)))
# (c) brute force for small m
cs = [0]; t = 1
for j in range(1, 13): t *= 3; cs.append(t.bit_length() - 1)
for L in (2, 3, 4):
    for m in (6, 9, 12):
        cnt = 0
        def rec(j, S):
            global cnt
            if j == m: cnt += 1; return
            for a in range(1, cs[j + 1] + L - S):
                if cs[j + 1] <= S + a <= cs[j + 1] + L - 1: rec(j + 1, S + a)
        rec(0, 0)
        M = mats(L); v = [1] + [0]*(L - 1)
        for j in range(m):
            d = cs[j + 1] - cs[j]; v = [int(sum(v[i]*M[d][i][k] for i in range(L))) for k in range(L)]
        print("L = %d, m = %d: (c) brute-force words %d, transfer matrices %d" % (L, m, cnt, sum(v)), end=" | ")
    print()
