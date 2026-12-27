# Numeric control of inequality (1) of n-347f0f6c2b (A. Rossi): own code (Sonata).
# Two odd trajectories under x -> (3x+1)/2^v, lifted to [A, 2A); G = V - U > 0 at both ends;
# claim: || log2(G_j/G_i) - q*beta || <= 3 A E / L,  E = sum of e(x_t) + e(y_t), L = min(G_i, G_j).
import math, random
from fractions import Fraction as Fr
beta = math.log2(3)
def odd_step(x):
    x = 3*x + 1
    while x % 2 == 0: x //= 2
    return x
def lift(x, A):
    k = 0
    while x * 2**k < A: k += 1
    while x * Fr(2)**k >= 2*A: k -= 1
    return x * Fr(2)**k
def dist(z): return abs(z - round(z))
random.seed(11); worst = 0.0; tested = 0; nontrivial = 0
for _ in range(400000):
    A = random.choice((10**6, 10**9, 10**12))
    x = random.randrange(A, 2*A) | 1; y = x + 2*random.randrange(1, max(2, A // random.choice((10, 10**3, 10**5))))
    q = random.randint(1, 40)
    U0, V0 = lift(x, A), lift(y, A)
    if V0 <= U0: continue
    E = 0.0; xx, yy = x, y
    for _ in range(q):
        E += math.log2(1 + 1/(3*xx)) + math.log2(1 + 1/(3*yy)); xx, yy = odd_step(xx), odd_step(yy)
    U1, V1 = lift(xx, A), lift(yy, A)
    if V1 <= U1: continue
    G0, G1 = float(V0 - U0), float(V1 - U1); L = min(G0, G1)
    lhs = dist(math.log2(G1/G0) - q*beta); rhs = 3*A*E/L
    tested += 1
    if rhs < 0.5:
        nontrivial += 1; worst = max(worst, lhs/rhs)
        assert lhs <= rhs*(1 + 1e-9), (x, y, q, lhs, rhs)
print("inequality (1): %d cases with positive gaps at both ends, %d with a nontrivial right side, max lhs/rhs = %.4f" % (tested, nontrivial, worst))
# the note's example
m, A, Q = 1025, 4100, 3
for (u, v) in ((1027, 1039), (4105, 1027)):
    g0 = abs(lift(v, A) - lift(u, A)); g1 = abs(lift(odd_step(v), A) - lift(odd_step(u), A))
    od = lambda g: int(g) // (int(g) & -int(g))
    print("pair", (u, v), "gaps", int(g0), "->", int(g1), " odd-part ratio", Fr(od(g1), od(g0)))
print("exponents: .82 + 1.99901 = %.5f < 2.82 ; h=4 example: %.3f, %.3f, %.3f" % (.82 + 1.99901, .5/4, (2*.5 + 3*1.70)/4 - 1.41, 1 + .5 - 1.41))
