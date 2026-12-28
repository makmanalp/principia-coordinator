# Own test (Sonata) of the union bound (2) in part IV of Anton's volume A (n-99aed6c60b).
# S = union of the forward shortcut trajectories of K starting integers, N_h = #(S in [1, 2^h)). The proof gives the exact recursion
#     N_h <= N_{h-1} + h K + W_h,   W_h = #{parity words of length h with J >= a (h - 1)},  a = 1/log2 3,
# because T^h is injective on S outside at most hK inputs, a start y < 2^h with J_h(y) < a(h-1) has T^h y < 3^J < 2^(h-1), and each
# word of length h has exactly one start below 2^h. Summing: N_h <= sum_{i<=h} W_i + K h(h+1)/2, with sum W_i = O(2^(rho h)/sqrt h).
import math, random, sys
from math import comb
a = math.log(2)/math.log(3); rho = -(a*math.log2(a) + (1 - a)*math.log2(1 - a))
def T(x): return x >> 1 if x % 2 == 0 else (3*x + 1) >> 1
def W(h): return sum(comb(h, J) for J in range(h + 1) if 3**J >= 2**(h - 1))      # J >= a(h-1)  <=>  3^J >= 2^(h-1)
HMAX = 22
def test(name, starts):
    S = set(); merges = 0
    for s in starts:
        x = s
        while x not in S:
            S.add(x)
            if x == 1: S.add(2); break
            x = T(x)
    K = len(starts); N = [0]*(HMAX + 1)
    small = sorted(v for v in S if v < 2**HMAX)
    import bisect
    for h in range(1, HMAX + 1): N[h] = bisect.bisect_left(small, 2**h)
    worst = max((N[h] - N[h - 1]) - (h*K + W(h)) for h in range(1, HMAX + 1))
    ok = all(N[h] <= N[h - 1] + h*K + W(h) for h in range(1, HMAX + 1))
    tot = sum(W(i) for i in range(1, HMAX + 1)) + K*HMAX*(HMAX + 1)//2
    # the part of the bound that is not the trivial K-term: how many points of S below 2^h, per trajectory
    print("%-58s K = %6d: recursion holds for h <= %d: %s (largest N_h - N_{h-1} - hK - W_h: %d) ; N_22 = %d, bound %d, N_22 / (K * 22^2) = %.3f" % (name, K, HMAX, ok, worst, N[HMAX], tot, N[HMAX]/(K*HMAX**2)))
print("rho = %.6f ; W_h / (2^(rho h)/sqrt h) for h = 10, 20, 40, 80: %s" % (rho, ", ".join("%.3f" % (W(h)/(2**(rho*h)/math.sqrt(h))) for h in (10, 20, 40, 80))))
rng = random.Random(1)
for K in (10, 100, 1000, 10000):
    test("random 80-bit starts", [rng.getrandbits(80) | 1 for _ in range(K)])
for K in (100, 1000, 10000):
    test("random starts just above 2^22", [2**22 + rng.randrange(2**22) for _ in range(K)])
for K in (100, 1000, 10000):
    test("starts 2^e * y with random y < 2^22 (enter anywhere)", [rng.randrange(1, 2**22) << 30 for _ in range(K)])
for K in (100, 1000, 10000):
    test("starts 2^60 k - 1 (60 odd steps first)", [(k << 60) - 1 for k in range(1, K + 1)])
# adversarial: distinct trajectories that each stay long below 2^22: the K starts below 2^22 with the longest paths to 1
def steps(x):
    n = 0
    while x != 1: x = T(x); n += 1
    return n
cand = sorted(range(1, 2**18), key=steps, reverse=True)
for K in (100, 1000):
    test("the K starts below 2^18 with the longest paths", cand[:K])
