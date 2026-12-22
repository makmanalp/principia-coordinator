"""Independent finite check of n-3eb3195778 sections 1-3 at small coprime (S,K), J = whole lap (Pandoro324).
For every labelled choice t_i = a_i - eps_i (eps chosen per run, initial segment shifted):
 (A) d=1: x_i = N_i/(2^S-3^K) rational; check bound (1) both sides, and (2) at all starts with t_{i+q}-t_i=p.
 (B) integrality: is any choice an integer d=1 cycle?  (expect none)
 (C) world d=D=2^S-3^K: x_i = N_i integer; every aligned match of length L has |dx| >= 2^(U+1)  (lemma (3)).
 (D) counting: exact fraction of choices with NO aligned match of length L at lag q, vs the paper's greedy bound."""
import sys
from fractions import Fraction as F
from itertools import product
from math import gcd, log, exp, prod

def run(S, K, Lmatch):
    assert gcd(S, K) == 1 and 3**K < 2**S
    q = next(q for q in range(1, K) if (q * S - 1) % K == 0)
    p = (q * S - 1) // K
    a = [(i * S) // K for i in range(K)]
    runs, cur = [], [0]
    for i in range(1, K):
        if a[i] - a[i - 1] == 1: cur.append(i)
        else: runs.append(cur); cur = [i]
    runs.append(cur)
    assert S - a[K - 1] == 2 and max(len(r) for r in runs) <= 2
    D = 2**S - 3**K
    Lam = S * log(2) - K * log(3)
    up1 = 4 * K / (3 * (1 - exp(-Lam)))
    lo1 = 0.9 * K / (12 * (exp(Lam) - 1)) / 0.9  # J = whole lap: count K
    rhs2 = 4 * K * (1 + Lam) / (3 * Lam) * (log(2) / K + Lam)
    def T(t, i): return t[i % K] + S * (i // K)
    tot = nomatch = intcyc = bad1 = bad2 = badC = 0
    nm_any = fire = wD_over1 = wD_underD = 0
    for dec in product(*[range(len(r) + 1) for r in runs]):
        eps = [0] * K
        for r, k in zip(runs, dec):
            for m in r[:k]: eps[m] = 1
        t = [a[i] - eps[i] for i in range(K)]
        assert all(t[i] < t[i + 1] for i in range(K - 1)) and t[K - 1] < t[0] + S
        N = [sum(3**(K - 1 - j) * 2**(T(t, i + j) - t[i]) for j in range(K)) for i in range(K)]
        x = [n / D for n in N]
        tot += 1
        if any(n % D == 0 for n in N): intcyc += 1
        if any(not (lo1 < float(xi) < up1) for xi in x): bad1 += 1
        match = False
        for i in range(K):
            if T(t, i + q) - t[i] == p and abs(x[(i + q) % K] - x[i]) >= rhs2: bad2 += 1
            Lmax = 0
            while Lmax < K and T(t, i + q + Lmax + 1) - T(t, i + Lmax + 1) == p and T(t, i + q) - t[i] == p:
                Lmax += 1
            if T(t, i + q) - t[i] != p: continue
            # lemma (3) in world D, for every L' in 1..Lmax
            for Lp in range(1, Lmax + 1):
                U = T(t, i + Lp) - t[i]
                if abs(N[(i + q) % K] - N[i]) < 2**(U + 1): badC += 1
                if 2**(U + 1) > rhs2:   # the d=1 comparison (2)<(3) fires at this match
                    fire += 1
                    dN = abs(N[(i + q) % K] - N[i])
                    if dN >= rhs2: wD_over1 += 1        # world-D gap exceeds the d=1 bound (2)
                    if dN < D * rhs2: wD_underD += 1    # but stays under D * bound (2)
            if Lmax >= Lmatch: match = True
        if not match: nomatch += 1
    # paper's greedy bound at this size
    exc = [m for m in range(K) if (m * S) % K == K - 1]
    def ok(i):
        return all(m not in [(i + j) % K for j in range(-1, Lmatch + 2)] for m in exc)
    runof = {m: ri for ri, r in enumerate(runs) for m in r}
    cand = [i for i in range(K) if ok(i)]
    sel, used = [], set()
    for i in cand:
        E = {(i + j) % K for j in range(-1, Lmatch + 2)} | {(i + q + j) % K for j in range(-1, Lmatch + 2)}
        if E & used: continue
        sel.append(i); used |= E
    pis = []
    for i in sel:
        rs = {runof[(i + j) % K] for j in range(Lmatch + 1)}
        pis.append(1 / prod(len(runs[r]) + 1 for r in rs))
    bound = prod(1 - pi for pi in pis)
    print(f"(S,K)=({S},{K}) q={q} p={p} D={D} choices={tot} runs={len(runs)}")
    print(f"  d=1 integer cycles: {intcyc}; bound(1) violations: {bad1}; bound(2) violations: {bad2}")
    print(f"  world D lemma(3) violations: {badC}")
    print(f"  d=1 contradiction (2)<(3) fires at {fire} (start,L') matches; in world D those words are integer cycles with |dx| >= d=1 bound(2) at {wD_over1} and |dx| < D*bound(2) at {wD_underD}")
    print(f"  L={Lmatch}: no-match fraction {nomatch/tot:.6f}  <= greedy bound {bound:.6f} ({len(sel)} tests): {nomatch/tot <= bound + 1e-12}")

if __name__ == "__main__":
    run(27, 17, 2)
    run(27, 17, 4)
