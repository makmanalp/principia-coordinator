"""(8_m) check: for a cycle of x -> (3x+c)/2^v (shortcut form), m blocks, K odd steps, S steps:
 (i)  |Lam| < |c| m / x_min,  Lam = S ln2 - K ln3          (Eliahou / Hercher Thm 16 type)
 (ii) n_{i+1} + c < (n_i + c)^delta  at successive local minima  (Hercher Lemma 20 type, c > 0)
 (iii) log2(x_min + c) >= K (strict if m >= 2) / (m delta^(m-1))               (from (ii) around the cycle + Lemma 8)
 hence (8_m): K/(m delta^(m-1)) < log2(c + c m/|Lam|).
Broken control: drop c (use c = 1) in (8_m).  Also: Rhin cutoffs K_m from (8_m) with |Lam| >= S^-13.3.
Stdlib; exact integers for the orbits, floats for logs (margins printed)."""
from math import log, log2

D = log2(3)


def cycle(x0: int, c: int) -> list[int]:
    xs, x = [], x0
    while True:
        xs.append(x)
        x = (3 * x + c) // 2 if x % 2 else x // 2
        if x == x0:
            return xs


def analyse(x0: int, c: int) -> None:
    xs = cycle(x0, c)
    S, K = len(xs), sum(x % 2 for x in xs)
    n = len(xs)
    mins = [i for i in range(n) if xs[i] % 2 and xs[i - 1] % 2 == 0]   # start of an odd run = local min
    m = len(mins)
    lam = S * log(2) - K * log(3)
    xmin = min(xs)
    ok_i = abs(lam) < abs(c) * m / xmin
    vals = [xs[i] for i in mins]
    ok_ii = all(vals[(j + 1) % m] + c < (vals[j] + c) ** D for j in range(m)) if c > 0 else None
    lhs = K / (m * D ** (m - 1))
    ok_iii = log2(xmin + c) >= lhs and (m == 1 or log2(xmin + c) > lhs) if c > 0 else None
    rhs_c = log2(abs(c) + abs(c) * m / abs(lam))
    rhs_broken = log2(1 + m / abs(lam))
    print(f"c={c:+d} min={xmin} S={S} K={K} m={m} Lam={lam:.3e} (i){ok_i} (ii){ok_ii} (iii){ok_iii} "
          f"(8_m): {lhs:.3f} < {rhs_c:.3f} {'OK' if lhs < rhs_c else 'FAIL'}; c-dropped rhs {rhs_broken:.3f} "
          f"{'wrongly excludes' if lhs >= rhs_broken else 'passes'}")


for x0, c in [(187, 5), (347, 5), (19, 5), (23, 5), (17, -1), (5, -1), (1, 1)]:
    analyse(x0, c)

# Rhin cutoffs: K/(m delta^(m-1)) < log2(1 + m S^13.3), S <= delta*K + 1 (cycle: S/K -> delta from above)
print("m  K-cutoff  S-cutoff(~delta K)  vs landed finite check S<3515")
for m in list(range(1, 9)) + [14, 91]:
    K = 1
    while K / (m * D ** (m - 1)) < log2(m) + 13.3 * log2(D * K + 1) + 1e-9 + log2(1 + 1 / (m * (D * K + 1) ** 13.3)):
        K = K + 1 if K < 10**4 else int(K * 1.0001) + 1
    print(f"{m:3d}  {K:.4g}  {D*K+1:.4g}  {'covered' if D*K+1 < 3515 else 'not covered'}")
