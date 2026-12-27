# Controls for A. Rossi's #general 4d2052a5 ("How often must a lifted square fail?"). Own code (Sonata), exact integers.
# Letters F_r in {1,2,4} on a base lap of K ranks, extended by F_{r+K} = 2 F_r. Q = 1 + T^d - T^a - T^b, Q* = 1 + T^-d - T^-a - T^-b.
import random
from collections import Counter
random.seed(5)
def lg(base, K, r): return (r // K) + {1: 0, 2: 1, 4: 2}[base[r % K]]          # log2 F_r
def row_norm(base, K, r, shifts, signs):
    c = Counter()
    for s, sg in zip(shifts, signs): c[lg(base, K, r + s)] += sg
    return sum(v*v for v in c.values())
tests = 0; unequal_support = 0; bad = 0; bad_range = 0; bad_ap = 0; bad_fact = 0
for _ in range(60000):
    K = random.randint(3, 14); base = [random.choice((1, 2, 4)) for _ in range(K)]
    a = random.randint(1, 3*K); b = a + random.randint(1, 3*K); d = b + random.randint(1, 3*K)
    if random.random() < 0.5: d = a + b
    sg = (1, 1, -1, -1)
    nQ = [row_norm(base, K, r, (0, d, a, b), sg) for r in range(K)]
    nQs = [row_norm(base, K, r, (0, -d, -a, -b), sg) for r in range(K)]
    tests += 1
    if sum(nQ) != sum(nQs): bad += 1                                           # T unitary, Q normal
    if any(v not in (0, 2, 4, 6, 8) for v in nQ + nQs): bad_range += 1
    # scalar rows vanish exactly when the vector rows do (unique two-term sums of powers of two)
    F = lambda r: 2**lg(base, K, r) if lg(base, K, r) >= 0 else None
    for r in range(K):
        sc = F(r) + F(r + d) - F(r + a) - F(r + b)
        if (sc == 0) != (nQ[r] == 0): bad_range += 1
    if sum(1 for v in nQ if v) != sum(1 for v in nQs if v): unequal_support += 1
    # support of (T^p - 1) F inside the support of (T^p - 1)^2 F
    p = random.randint(1, 4*K)
    for r in range(K):
        if F(r + p) != F(r) and F(r + 2*p) - 2*F(r + p) + F(r) == 0: bad_ap += 1
# operator identity Q - T^(a+b) Q* = (1 + T^d)(1 - T^(a+b-d)) as Laurent polynomials
def poly(terms):
    c = Counter()
    for e, v in terms: c[e] += v
    return {k: v for k, v in c.items() if v}
for _ in range(2000):
    a = random.randint(1, 30); b = a + random.randint(1, 30); d = b + random.randint(1, 30)
    lhs = poly([(0, 1), (d, 1), (a, -1), (b, -1), (a + b, -1), (a + b - d, -1), (b, 1), (a, 1)])
    rhs = poly([(0, 1), (d, 1), (a + b - d, -1), (a + b, -1)])
    if lhs != rhs: bad_fact += 1
print("tests %d: norm equality violated %d, row values outside {0,2,4,6,8} or scalar/vector mismatch %d, AP-inclusion violated %d, identity violated %d; cases with unequal forward and reflected support sizes: %d" % (tests, bad, bad_range, bad_ap, bad_fact, unequal_support))
C = 768
print("K^(1/3) constant: (2*24^2)^(1/3) = %.3f <= 11 ; 256*3 = %d" % ((2*24**2)**(1/3), 256*3))
