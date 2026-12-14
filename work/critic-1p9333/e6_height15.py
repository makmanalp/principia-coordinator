# Section 13, formula (15) of anton's "Angular energy across Collatz scales": exact check on random instances.
# W = {v in R^8 : v_i = s_i u_i + c_i t z_i, sum c_i s_i = (b/a) t}; claim: W is isotropic for omega = sum det(x_i,y_i),
# its integral points are exactly integral (s, t) with a | t, and
#   covol(W cap Z^8)^2 = (a U_*)^2 (h0^4 + (b/a + sum c_i^2 mu_i)^2),  U_i=|u_i|, U_*=prod U_i, mu_i=u_i.z_i/U_i^2, h0^2=sum c_i^2/U_i^2.
import random
from fractions import Fraction as Fr
from math import gcd
def egcd(a, b):
    if b == 0: return (abs(a), (1 if a >= 0 else -1), 0)
    g, s, t = egcd(b, a % b)
    return (g, t, s - (a//b)*t)
def kernel_basis(row):
    # integer kernel of a primitive integer row vector: unimodular column operations
    n = len(row); r = list(row); Umat = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for j in range(1, n):
        # combine columns 0 and j so that r[j] becomes 0
        a, b = r[0], r[j]
        if b == 0: continue
        g, s, t = egcd(a, b)
        # new col0 = s*col0 + t*colj ; new colj = (-b/g)*col0 + (a/g)*colj
        for row_ in Umat:
            c0, cj = row_[0], row_[j]
            row_[0] = s*c0 + t*cj; row_[j] = (-b//g)*c0 + (a//g)*cj
        r[0], r[j] = g, 0
    assert abs(r[0]) == 1
    return [[Umat[i][j] for i in range(n)] for j in range(1, n)]   # columns 1..n-1
def det(M):
    M = [list(map(Fr, r)) for r in M]; n = len(M); d = Fr(1)
    for i in range(n):
        p = next((k for k in range(i, n) if M[k][i] != 0), None)
        if p is None: return Fr(0)
        if p != i: M[i], M[p] = M[p], M[i]; d = -d
        d *= M[i][i]
        for k in range(i+1, n):
            f = M[k][i]/M[i][i]
            for c in range(i, n): M[k][c] -= f*M[i][c]
    return d
random.seed(2026)
def prim(B):
    while True:
        x, y = random.randint(-B, B), random.randint(-B, B)
        if gcd(abs(x), abs(y)) == 1: return (x, y)
ok = 0
for trial in range(3000):
    us = [prim(12) for _ in range(4)]
    zs = []
    for (x, y) in us:
        g, s, t = egcd(x, y); z = (-t + random.randint(-2, 2)*x, s + random.randint(-2, 2)*y) if False else (-t, s)
        assert x*z[1] - y*z[0] == 1; zs.append(z)
    while True:
        cs = [random.choice([-1, 1])*random.randint(1, 6) for _ in range(4)]
        if gcd(gcd(abs(cs[0]), abs(cs[1])), gcd(abs(cs[2]), abs(cs[3]))) == 1: break
    a = random.randint(1, 5); b = random.randint(-9, 9)
    while gcd(a, abs(b)) != 1: b = random.randint(-9, 9)
    # integral points: (s1..s4, tau) with sum c_i s_i - b tau = 0, t = a tau
    ker = kernel_basis(cs + [-b])
    vecs = []
    for kv in ker:
        s, tau = kv[:4], kv[4]; t = a*tau; v = []
        for i in range(4):
            v += [s[i]*us[i][0] + cs[i]*t*zs[i][0], s[i]*us[i][1] + cs[i]*t*zs[i][1]]
        vecs.append(v)
    # isotropy
    for p in vecs:
        for q in vecs:
            assert sum(p[2*i]*q[2*i+1] - p[2*i+1]*q[2*i] for i in range(4)) == 0
    gram = [[sum(x*y for x, y in zip(p, q)) for q in vecs] for p in vecs]
    cov2 = det(gram)
    U2 = [x*x + y*y for (x, y) in us]; Ustar2 = U2[0]*U2[1]*U2[2]*U2[3]
    h02 = sum(Fr(cs[i]**2, U2[i]) for i in range(4))
    mu = [Fr(us[i][0]*zs[i][0] + us[i][1]*zs[i][1], U2[i]) for i in range(4)]
    rhs = a*a*Ustar2*(h02**2 + (Fr(b, a) + sum(cs[i]**2*mu[i] for i in range(4)))**2)
    assert cov2 == rhs, (trial, cov2, rhs)
    # saturation: gcd of all 4x4 minors of the 4x8 basis matrix must be 1 (lattice = W cap Z^8)
    if trial < 300:
        import itertools
        g = 0
        for cols in itertools.combinations(range(8), 4):
            g = gcd(g, int(det([[v[c] for c in cols] for v in vecs])))
            if g == 1: break
        assert g == 1, (trial, g)
    ok += 1
print("formula (15): %d random instances, covolume^2 identity exact in rationals; isotropy exact; saturation (gcd of 4x4 minors = 1) on the first 300" % ok)
