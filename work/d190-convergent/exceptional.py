"""Which convergents of log_2 3 meet the leftover's necessary condition K^(7/5)|Lambda| < c?

Exact identity (Lemma L): for K = q_n, S = p_n, |Lambda| = ln2 / (zeta_{n+1} q_n + q_{n-1}),
so M_n := K^(7/5)|Lambda| = ln2 * q_n^(2/5) / (zeta_{n+1} + q_{n-1}/q_n).
Lambda > 0 iff n odd (p_0/q_0 = 1/1).  zeta_{n+1} is taken from the next 40 partial quotients.
Usage: python3 -I exceptional.py cf_log2_3.txt
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction


def main() -> None:
    a = list(map(int, open(sys.argv[1]).read().split()))
    n_terms = len(a) - 45
    p0, q0, p1, q1 = 1, 0, a[0], 1  # p_{-1}/q_{-1}, p_0/q_0
    rows = []
    ln2 = math.log(2)
    for n in range(0, n_terms):
        if n > 0:
            p0, q0, p1, q1 = p1, q1, a[n] * p1 + p0, a[n] * q1 + q0
        # zeta_{n+1} from 40 further terms
        z = Fraction(a[n + 41])
        for k in range(n + 40, n, -1):
            z = a[k] + 1 / z
        zeta = float(z)
        logq = math.log(q1)
        logM = math.log(ln2) + 0.4 * logq - math.log(zeta + float(Fraction(q0, q1)))
        rows.append((n, q1, p1, a[n + 1], zeta, logM, logq))
    print("terms used", n_terms, "largest q ~ 1e%d" % int(rows[-1][6] / math.log(10)))
    print("n sign K S a_{n+1} zeta M=K^1.4|Lam| a_{n+1}>ln2*K^0.4-2")
    for n, q, p, an, zeta, logM, logq in rows[:16]:
        thr = ln2 * math.exp(0.4 * logq) - 2
        print(n, "+" if n % 2 else "-", q, p, an, f"{zeta:.4f}", f"{math.exp(logM):.4f}", an > thr)
    for sign, par in (("+", 1), ("-", 0)):
        ex = [(n, q, an, math.exp(lm)) for n, q, p, an, z, lm, lq in rows if n % 2 == par and lm < 0]
        print(f"side {sign}: convergents with M<1:", [(n, q if q < 10**12 else f"~1e{int(math.log10(q))}", an, round(M, 3)) for n, q, an, M in ex])
        # running minimum of log10 M beyond n >= 15
        best = sorted((lm / math.log(10), n, an, lq / math.log(10)) for n, q, p, an, z, lm, lq in rows if n % 2 == par and n >= 10)[:5]
        print(f"side {sign}: five smallest log10 M for n>=10:", [(round(b, 2), n, an, f"K~1e{lq:.0f}") for b, n, an, lq in best])
    # the exponent view: for which alpha is K^(1+alpha)|Lambda| < 1, i.e. alpha_n = log(zeta + ..)/log K - loglog
    big = sorted(((math.log(z + 1) - math.log(ln2)) / lq, n, an, lq / math.log(10)) for n, q, p, an, z, lm, lq in rows if n >= 10)[-6:]
    print("largest alpha_n = log(zeta+1)/log K (n>=10):", [(round(x, 4), n, an, f"K~1e{lq:.0f}", "+" if n % 2 else "-") for x, n, an, lq in big])


if __name__ == "__main__":
    main()
