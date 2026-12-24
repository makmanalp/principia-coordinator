"""Where inequality (1) of n-f892b33831 (alpha = 2/5) can first bite, as a function of the total
of its O_c(1) terms E0 (in trits = base-3 digits).  Floats; this is bookkeeping, not a proof.

(1):  log_3 K - log_3(2L+1) - log_3(n+1) - E0  <=  k * 2.489875,   k = ceil(0.4 x), x = log_3 K,
with the note's certified per-date rate  (5.06 (12a-19) + 11.93 (8-5a)) / 0.4, the spacing length
L = ceil(log_3(4Z)), Z = K/(3 Lambda) at Lambda = c K^(-7/5), and n = ceil(1.4 x - log_3 c).
A contradiction needs the left side to exceed the right.
"""
import math

a = math.log2(3)
coef = 5.06 * (12 * a - 19) + 11.93 * (8 - 5 * a)
print("limiting coefficient", coef, "margin", 1 - coef)
for c in (1.0, 3500.0):
    print("c =", c)
    for E0 in (0, 10, 20, 40, 60, 80, 100, 120):
        x = 10.0
        while True:
            L = math.ceil(2.4 * x + math.log(4 / (3 * c), 3))
            n = math.ceil(1.4 * x - math.log(c, 3))
            lhs = x - math.log(2 * L + 1, 3) - math.log(n + 1, 3) - E0
            rhs = coef * x  # k * rate with k = 0.4 x (ceil ignored: favourable)
            if lhs > rhs:
                break
            x += 1.0
        print(f"   E0 = {E0:4d} trits: first x = log_3 K with a contradiction = {x:8.0f}, K ~ 10^{x * math.log10(3):.0f}")
