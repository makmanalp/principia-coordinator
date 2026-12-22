"""d=1: admissible shapes (S,K) with S<=1e14 and the forced number of local minima m > X0*Lam (paper inequality)."""
from __future__ import annotations
from decimal import Decimal, getcontext
getcontext().prec = 80
L2, L3 = Decimal(2).ln(), Decimal(3).ln()
alpha = L3 / L2
# continued fraction of alpha
a, x = [], alpha
for _ in range(40):
    q = int(x); a.append(q); x = 1 / (x - q)
# all semiconvergents p/q (S/K) with p/q > alpha (Lam = p ln2 - q ln3 > 0): best upper approximations
cands = []
h0, h1, k0, k1 = 0, 1, 1, 0  # p_{-2}, p_{-1}, q_{-2}, q_{-1}
for n, an in enumerate(a):
    for t in range(1, an + 1):
        p, q = t * h1 + h0, t * k1 + k0
        if Decimal(p) / q > alpha:
            cands.append((p, q))
    h0, h1, k0, k1 = h1, an * h1 + h0, k1, an * k1 + k0
for X0exp in (68, 71):
    X0 = Decimal(2) ** X0exp
    print(f"# X0 = 2^{X0exp}: shape (S,K), Lam, admissible (Lam <= K ln(1+1/(3X0))), m_min = floor(X0*Lam)+1, m_min/K")
    for S, K in cands:
        if S > 10**14 or S < 10**9:
            continue
        lam = S * L2 - K * L3
        adm = lam <= K * (1 + 1 / (3 * X0)).ln()
        mmin = int(X0 * lam) + 1
        print(f"S={S} K={K} Lam={float(lam):.4e} adm={adm} m_min={mmin:.3e} m_min/K={mmin / K:.3e}")
