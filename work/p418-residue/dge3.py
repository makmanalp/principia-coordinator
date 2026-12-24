"""Pandoro418: the d >= 3 count of n-981bf06d26 section 2: K <= (9/4)(n+1)6^(n/5), n <= 1 + log3(128 G K^2).
Ratio (9/4)(n+1)6^(n/5)/K at the range ends, n = floor(1 + log3(128 G K^2)); plus the run-word inequalities."""
import math

for lk, G in [(10, 10), (15, 17), (15, 8000), (20, 84), (40, 8000), (2000, 8000)]:
    lnK = lk * math.log(10)
    n = math.floor(1 + (math.log(128 * G) + 2 * lnK) / math.log(3))
    lr = math.log(9 / 4) + math.log(n + 1) + n / 5 * math.log(6) - lnK
    print(f"K=10^{lk} G={G}: n={n} ratio={math.exp(lr):.4g}")
print("l+1 <= 6^(l/5) for l>=5:", all(l + 1 <= 6 ** (l / 5) for l in range(5, 400)))
print("l+1 <= 1.5*6^(l/5) for l>=0:", all(l + 1 <= 1.5 * 6 ** (l / 5) for l in range(0, 400)))
print("W bound log2(24 e^.177) =", math.log2(24 * math.exp(0.177)), "; Lambda bound ln24/18 =", math.log(24) / 18)
print("sigma-1 at Lambda=.177/K, K=1e10:", math.log2(3) - 1, "(+ ~2.6e-11)")
