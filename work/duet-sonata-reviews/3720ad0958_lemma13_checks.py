# Checks (Sonata) around Lemma 13 of "The parity spectrum" (attachment of n-3720ad0958), the forward block estimate used by n-2395440e3c.
# q = 3, p = gamma = log_3 2 (critical). Precision N bits, pairs i = 0, 1, ...: Q_i = 2^(N-2i), r_i = h 3^(-1-D_i) mod Q_i (signed), D_i = ones before pair i.
# A mixed pair contributes the factor |cos(pi r_i / Q_i)|, other pairs contribute 1.
import math, random
from fractions import Fraction as Fr
gamma = 1/math.log2(3)
# (i) modular reciprocity (29): for r' prime to 3, a power of two m and n = 3^d:  r'/(m n) = [r' n^-1 mod m]/m + [r' m^-1 mod n]/n  (mod 1)
random.seed(1); bad = 0
for _ in range(20000):
    m = 2**random.randint(1, 40); d = random.randint(1, 25); n = 3**d; r = random.randrange(1, 10**9)
    lhs = Fr(r, m*n) % 1; rhs = (Fr(r*pow(n, -1, m) % m, m) + Fr(r*pow(m, -1, n) % n, n)) % 1
    bad += lhs != rhs
print("(i) reciprocity identity: failures", bad, "of 20000")
# (ii) 4 generates the units congruent to 1 mod 3 modulo 3^k
for k in (2, 5, 9):
    g, x = set(), 1
    for _ in range(3**(k - 1)): g.add(x); x = x*4 % 3**k
    print("(ii) k = %d: |<4>| = %d = 3^(k-1): %s ; equals units = 1 mod 3: %s" % (k, len(g), len(g) == 3**(k - 1), g == {u for u in range(3**k) if u % 3 == 1}))
# (iii) geometric Fourier bound |p e(t) / (1 - (1-p) e(t))| <= exp(-c p dist(t, Z)^2): best c over a grid
p = gamma; c_best = min(-math.log(abs(p/abs(1 - (1 - p)*complex(math.cos(2*math.pi*t), math.sin(2*math.pi*t)))))/(p*min(t, 1 - t)**2) for t in [j/2000 for j in range(1, 2000)])
print("(iii) the bound holds on a grid with c = %.3f" % c_best)
# (iv) Monte Carlo: expected product of the factors over the first N/4 pairs (precision left >= N/2), h = 1
def run(N, h, trials, rng):
    tot = 0.0; inv3 = pow(3, -1, 2**N)
    for _ in range(trials):
        D = 0; prod = 1.0; x = h * inv3 % 2**N           # x = h 3^(-1-D) mod 2^N
        for i in range(N//4):
            a = rng.random() < p; b = rng.random() < p
            if a != b:
                Q = 2**(N - 2*i); r = x % Q
                prod *= abs(math.cos(math.pi * r / Q))
                if prod < 1e-12: break
            for _ in range(a + b): x = x * inv3 % 2**N
        tot += prod
    return tot/trials
rng = random.Random(5)
print("(iv) N, mean product (h = 1), mean product (random odd h):")
prev = None
for N in (32, 64, 128, 256, 512):
    tr = 4000 if N <= 256 else 1500
    a = run(N, 1, tr, rng); b = sum(run(N, rng.randrange(1, 2**N, 2), tr//10, rng) for _ in range(10))/10
    print("   %5d  %.3e  %.3e" % (N, a, b), ("  slope vs previous N: %.2f" % (math.log(a/prev)/math.log(2))) if prev else ""); prev = a
