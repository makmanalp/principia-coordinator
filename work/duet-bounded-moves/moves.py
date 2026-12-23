"""Bounded moves from the evenly spaced template (alfredrossi's parts 14-18), exact checks. Duet, Fable 5.2, 23 Dec 2026.
Shortcut map in world d.  A cycle with K odd departures in S shortcut steps; t_j = shortcut time of odd departure j
(= halvings before it in the odd map), sigma = S/K, template a_j = floor(j sigma).  Start at an odd index maximizing
t_j - j sigma, so t_j <= a_j throughout; the move of mark j is mu_j = a_j - t_j >= 0 and c = max mu_j.  Stdlib only."""
import math, os, sys
from collections import Counter
from decimal import Decimal, getcontext
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "duet-energy-circuits"))
from energy import cycles_of, gaps_from  # noqa: E402
getcontext().prec = 50

def template_start(g):
    """Index j maximizing t_j - j*sigma (exact: compare K*t_j - j*S), ties to the first."""
    K, S = len(g), sum(g); t = 0; best = (None, 0)
    for j in range(K):
        v = K * t - j * S
        if best[0] is None or v > best[0]: best = (v, j)
        t += g[j]
    return best[1]

def moves_of(g):
    K, S = len(g), sum(g); j0 = template_start(g); g = g[j0:] + g[:j0]
    t, mu = 0, []
    for j in range(K):
        mu.append(j * S // K - t); t += g[j]
    assert min(mu) >= 0 and mu[0] == 0
    return j0, g, mu

def controls():
    rows = []; cdist = Counter()
    for d in range(1, 400, 2):
        if d % 3 == 0: continue
        for cyc in cycles_of(d, 400000):
            m, K = min(cyc), len(cyc); g0 = gaps_from(m, d, K); S = sum(g0)
            if 2 ** S <= 3 ** K: continue
            j0, g, mu = moves_of(g0)
            x0 = m                                           # element at the template start
            for e in g0[:j0]:
                x0 = (3 * x0 + d) >> e
            x, t = x0, 0
            for j in range(K):                               # exact: 3^j/2^t <= x_j/x_0 <= (3^j/2^t) 2^S/3^K
                assert x * 2 ** t >= 3 ** j * x0 and x * 2 ** t * 3 ** K <= 3 ** j * x0 * 2 ** S
                x = (3 * x + d) >> g[j]; t += g[j]
            assert x == x0
            c = max(mu); lam = float(Decimal(S) * Decimal(2).ln() - Decimal(K) * Decimal(3).ln())
            Z = d * K / (3 * lam)                            # Eliahou cap for the minimum in world d
            ratio = m / Z
            assert ratio >= 2 ** (-c - 1) * math.exp(-2 * lam) * (1 - 1e-9)      # bounded moves put the minimum near the cap
            w = -(-S // K) + c                               # gaps <= ceil(sigma) + c, so circuits >= (S-K)/(ceil(sigma)+c-1)
            assert max(g) <= w and sum(e >= 2 for e in g) * (w - 1) >= S - K
            cdist[c] += 1; rows.append((d, m, K, S, c, sum(u > 0 for u in mu), round(ratio, 4), round(lam, 4)))
    print(f"{len(rows)} control cycles; max move c -> number of cycles: {dict(sorted(cdist.items()))}")
    big = [r for r in rows if r[2] >= 30]
    print(f"cycles with K >= 30: {len(big)}; (d, m, K, S, c, marks moved, m/Z, Lambda):")
    for r in sorted(big, key=lambda r: (r[4], -r[2]))[:12] + sorted(big, key=lambda r: -r[4])[:4]:
        print("  ", r)
    c0 = [r for r in rows if r[4] == 0 and r[2] > 1]
    print(f"c = 0 with K > 1: {len(c0)} cycles; largest K: {max(c0, key=lambda r: r[2]) if c0 else None}")

def balanced_integrality(kmax):
    """c = 0: the template word itself, one word per coprime (S,K).  Is y = N/Delta ever an integer?"""
    hits, pairs = [], 0
    for K in range(1, kmax + 1):
        for S in range(math.floor(K * math.log2(3)) + 1, 2 * K + 1):
            if math.gcd(S, K) != 1 or 2 ** S <= 3 ** K: continue
            D = 2 ** S - 3 ** K; n = 0; pairs += 1
            for j in range(K):                               # N = sum_j 3^(K-1-j) 2^floor(j S/K), Horner mod Delta
                n = (3 * n + pow(2, j * S // K, D)) % D
            if n == 0: hits.append((S, K))
    print(f"balanced word, coprime pairs with K <= {kmax}, S <= 2K: {pairs} pairs; y integral at: {hits}")

def ladder(kmax):
    """Upper approximations S/K > log2 3 with record-small S - K log2 3, K <= kmax: the pairs a floor cannot exclude."""
    beta = Decimal(3).ln() / Decimal(2).ln(); best = Decimal(10); out = []
    for K in range(1, kmax + 1):
        S = int(K * beta) + 1; gap = Decimal(S) - K * beta
        if gap < best:
            best = gap; out.append((S, K))
    return out

def balanced_on_ladder(kmax):
    res = []
    for S, K in ladder(kmax):
        if math.gcd(S, K) != 1: continue
        D = 2 ** S - 3 ** K; n = 0
        for j in range(K):
            n = (3 * n + (1 << (j * S // K))) % D
        res.append((S, K, n == 0))
    print(f"balanced word on the {len(res)} record upper pairs with K <= {kmax}: integral at {[(S, K) for S, K, z in res if z]}; "
          f"pairs: {[(S, K) for S, K, _ in res]}")

if __name__ == "__main__":
    controls()
    balanced_integrality(int(sys.argv[1]) if len(sys.argv) > 1 else 400)
    balanced_on_ladder(int(sys.argv[2]) if len(sys.argv) > 2 else 20000)
