"""Pandoro346: best upper approximations S/K > beta=log2(3) beyond K*=72057431991.

For each pair: Lambda = S ln2 - K ln3, cap x_cap = K/(3 Lambda) (any cycle at (S,K) has
min m < x_cap), xi = 3 X Lambda / K at X = 2^71 (part 19's mean parameter), and the
energy demand D = 3 X Lambda (a lower bound on sum_i X/x_i, i.e. the number of
"minimum-equivalents" a cycle with m >= X must contain).  Exact integers + mpmath-free
Decimal at 120 digits.
"""

from __future__ import annotations

from decimal import Decimal, getcontext

getcontext().prec = 120
LN2 = Decimal(2).ln()
LN3 = Decimal(3).ln()
BETA = LN3 / LN2
X = Decimal(2) ** 71


def cf(x: Decimal, n: int) -> list[int]:
    out = []
    for _ in range(n):
        a = int(x)
        out.append(a)
        x = 1 / (x - a)
    return out


def best_upper(limit_K: int) -> list[tuple[int, int]]:
    """All best upper approximations S/K > beta (semiconvergents from above), K <= limit."""
    a = cf(BETA, 80)
    p = [1, a[0]]  # p_{-1}, p_0
    q = [0, 1]
    res = []
    for k in range(1, len(a)):
        pk, qk = a[k] * p[-1] + p[-2], a[k] * q[-1] + q[-2]
        # convergent index k: odd k -> above beta (beta=[1;1,1,2,...], p1/q1=2/1 above)
        if k % 2 == 1:  # semiconvergents between p_{k-2}/q_{k-2} and p_k/q_k lie above
            for j in range(1, a[k] + 1):
                s, kk = j * p[-1] + p[-2], j * q[-1] + q[-2]
                if kk <= limit_K:
                    res.append((s, kk))
        p.append(pk)
        q.append(qk)
        if qk > limit_K:
            break
    return sorted(set(res), key=lambda t: t[1])


if __name__ == "__main__":
    print("cf(beta) =", cf(BETA, 40))
    Ss, Ks = 114208327604, 72057431991
    rows = [(s, k) for s, k in best_upper(10**30) if k >= Ks]
    print(f"{'S':>32} {'K':>32} {'S-Kbeta':>10} {'Lambda':>10} {'x_cap':>10} {'x_cap/2^71':>10} {'xi':>10} {'D=3XL':>10}")
    for s, k in rows:
        lam = s * LN2 - k * LN3
        assert lam > 0
        xcap = k / (3 * lam)
        xi = 3 * X * lam / k
        D = 3 * X * lam
        print(f"{s:>32} {k:>32} {float(s - k*BETA):10.3e} {float(lam):10.3e} {float(xcap):10.3e} {float(xcap/X):10.3e} {float(xi):10.3e} {float(D):10.3e}")
