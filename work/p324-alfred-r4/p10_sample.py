"""Sampled (not exhaustive) check of the section-3 counting at a medium coprime shape (Pandoro324).
Uniform per-run choices on the whole lap; compare the no-match fraction at lag q (qS-pK=1), length L,
with the paper's greedy product bound prod(1-pi_k). Computed by sampling only."""
import random
from math import gcd, prod
def go(S, K, L, n=20000, seed=1):
    assert gcd(S, K) == 1
    q = next(q for q in range(1, K) if (q * S - 1) % K == 0); p = (q * S - 1) // K
    a = [(i * S) // K for i in range(K)]
    runs, cur = [], [0]
    for i in range(1, K):
        if a[i] - a[i - 1] == 1: cur.append(i)
        else: runs.append(cur); cur = [i]
    runs.append(cur)
    runof = {m: ri for ri, r in enumerate(runs) for m in r}
    exc = {m for m in range(K) if (m * S) % K == K - 1}
    cand = [i for i in range(K) if not exc & {(i + j) % K for j in range(-1, L + 2)}]
    sel, used = [], set()
    for i in cand:
        E = {(i + j) % K for j in range(-1, L + 2)} | {(i + q + j) % K for j in range(-1, L + 2)}
        if not E & used: sel.append(i); used |= E
    bound = prod(1 - 1 / prod(len(runs[r]) + 1 for r in {runof[(i + j) % K] for j in range(L + 1)}) for i in sel)
    rng = random.Random(seed); nomatch = 0
    T = lambda t, i: t[i % K] + S * (i // K)
    for _ in range(n):
        eps = [0] * K
        for r in runs:
            k = rng.randrange(len(r) + 1)
            for m in r[:k]: eps[m] = 1
        t = [a[i] - eps[i] for i in range(K)]
        if not any(all(T(t, i + q + j) - T(t, i + j) == p for j in range(L + 1)) for i in range(K)): nomatch += 1
    print(f"(S,K)=({S},{K}) q={q} L={L}: sampled no-match {nomatch/n:.4f} (n={n}) vs greedy bound {bound:.4f} [{len(sel)} tests]")
go(485, 306, 4); go(485, 306, 6); go(1054, 665, 6, 5000)
