"""Exact-integer checks for part think-b35380157271 (Duet, Fable 5.2). Stdlib only.
Odd map x -> (3x+d)/2^e.  A cycle read from its minimum has K odd elements, gaps e_0..e_{K-1}, S = sum e_j,
s_j = e_0+...+e_{j-1}, delta_j = s_j - j, N = sum_j 3^(K-1-j) 2^(s_j), Delta = 2^S - 3^K, x_min = d N / Delta.
Energy E = 3 Lambda x_min / d, floor F = (3^K - 2^K)/Delta, circuits = number of gaps >= 2."""
import math
from fractions import Fraction as Fr
from decimal import Decimal, getcontext
getcontext().prec = 60

def N_of(gaps):
    K, s, n = len(gaps), 0, 0
    for j, e in enumerate(gaps):
        n += 3 ** (K - 1 - j) * 2 ** s
        s += e
    return n

def min_rotation(gaps):
    """The rotation of the word whose N is least (the cycle read from its minimum), by exact comparison."""
    K = len(gaps); best = None
    for i in range(K):
        g = gaps[i:] + gaps[:i]; n = N_of(g)
        if best is None or n < best[0]:
            best = (n, g)
    return best[1]

def run1(gaps):  # r = number of leading gaps equal to 1
    r = 0
    while r < len(gaps) and gaps[r] == 1:
        r += 1
    return r

def lam(S, K):
    return Decimal(S) * Decimal(2).ln() - Decimal(K) * Decimal(3).ln()

def stats(gaps):
    K, S = len(gaps), sum(gaps); D = 2 ** S - 3 ** K; N = N_of(gaps); L = lam(S, K)
    E = 3 * L * Decimal(N) / Decimal(D); Efloor = 3 * L * Decimal(3 ** K - 2 ** K) / Decimal(D)
    return K, S, D, N, E, Efloor

def lemma_A_bound(K, r):  # least N for a word with exactly r leading gap-1 steps, r <= K-2
    return 3 ** K + 2 ** (r + 1) * 3 ** (K - r - 1) - 2 ** (K + 1)

def cycles_of(d, limit):
    seen, out = set(), []
    for n in range(1, limit, 2):
        if math.gcd(n, d) != 1: continue
        x, path = n, set()
        while x not in path and x not in seen:
            path.add(x); x = 3 * x + d
            while x % 2 == 0: x //= 2
        if x in path and x not in seen:
            cyc, y = [], x
            while True:
                cyc.append(y); y = 3 * y + d
                while y % 2 == 0: y //= 2
                if y == x: break
            out.append(cyc)
        seen |= path
    return out

def gaps_from(x0, d, K):
    g, x = [], x0
    for _ in range(K):
        y, e = 3 * x + d, 0
        while y % 2 == 0: y //= 2; e += 1
        g.append(e); x = y
    assert x == x0
    return g

def check_small_worlds(limit=lambda d: 60 * d + 3000):
    tot = fails = tight = mut_fail = lat_fail = b_fail = b_tight = lm_fail = 0
    for d in range(1, 400):
        if d % 2 == 0 or d % 3 == 0: continue
        for cyc in cycles_of(d, limit(d)):
            m = min(cyc); K = len(cyc); g = gaps_from(m, d, K); S = sum(g); D = 2 ** S - 3 ** K
            if D <= 0: continue
            N = N_of(g); tot += 1
            assert m * D == d * N
            r = run1(g)
            assert r < K and (m + d) % 2 ** (r + 1) == 0 and (m + d) % 2 ** (r + 2) != 0   # 2^(r+1) exactly divides x_min + d
            if r <= K - 2:
                b = lemma_A_bound(K, r)
                fails += N < b; tight += N == b
                mut_fail += N < b + 3 ** (K - r - 2)        # mutated (stronger) bound: must fail somewhere
            lat_fail += m + d < 2 ** (r + 1)
            n = sum(e >= 2 for e in g)                      # circuits; Lemma B: least N for n circuits
            bB = 3 ** K - 2 ** K + sum(3 ** (n - 1 - i) * 2 ** (K - n + i) * (2 ** i - 1) for i in range(1, n))
            b_fail += N < bB; b_tight += N == bB
            X = Fr(N - (3 ** K - 2 ** K), 3 ** (K - 1))     # excess sum; other local minima are >= m / (2X)
            x = m
            for j in range(K - 1):
                y = 3 * x + d
                while y % 2 == 0: y //= 2
                x = y
                if g[j] >= 2:
                    lm_fail += Fr(x) < Fr(m) / (2 * X)
    print(f"3x+d, d<400 prime to 6: {tot} primitive positive cycles with Delta>0; Lemma A violated on {fails}, tight on {tight}; "
          f"mutated bound violated on {mut_fail}; x_min + d >= 2^(r+1) violated on {lat_fail}; "
          f"Lemma B violated on {b_fail}, tight on {b_tight}; local-minimum bound violated on {lm_fail}")

def one_circuit_controls():
    print("one-circuit-word controls (gaps 1^(K-1), S-K+1):")
    for S, K in ((8, 5), (65, 41), (485, 306), (24727, 15601)):
        g = [1] * (K - 1) + [S - K + 1]; D = 2 ** S - 3 ** K; N = N_of(g); d1 = D // math.gcd(D, N); x0 = d1 * N // D
        assert N == 3 ** K - 2 ** K and (x0 + d1) % 2 ** K == 0
        L = lam(S, K); E = 3 * L * Decimal(N) / Decimal(D)
        print(f"  ({S},{K}): d1 has {d1.bit_length()} bits, x_min {x0.bit_length()} bits, E = {E:.6f}, r = {K-1}; "
              f"lattice bound x_min >= 2^(r+1) - d1 is {'vacuous' if 2 ** K <= d1 else 'not vacuous'}; "
              f"d=1 form 'y >= 2^(r+1) - 1' on y = x_min/d1: {'holds' if Fr(x0, d1) >= 2 ** K - 1 else 'FALSE'}")

def many_circuit_control(S, K, eta, c):
    """delta_j = max(0, floor(log2(3/2)*(1-eta)*j - c)) for j < K, the rest of S in the last gap."""
    a = math.log2(1.5) * (1 - eta)
    delta = [max(0, math.floor(a * j - c)) for j in range(K)]
    gaps = [1 + delta[j + 1] - delta[j] for j in range(K - 1)]
    gaps.append(S - sum(gaps))
    assert gaps[-1] >= 1
    g = gaps
    Kk, SS, D, N, E, Ef = stats(g)
    d = D // math.gcd(D, N); x0 = d * N // D
    x, lo = x0, x0                                       # follow the orbit of 3x+d exactly: same word, and x0 is its minimum
    for e in g:
        y = 3 * x + d
        assert y % 2 ** e == 0 and (y >> e) % 2 == 1
        x = y >> e; lo = min(lo, x)
    assert x == x0 and lo == x0
    if K <= 400:
        assert min_rotation(gaps) == gaps
    assert Fr(x0, d) < 2 ** (run1(g) + 1) - 1            # the d = 1 lattice statement is false on this control
    circ = sum(e >= 2 for e in g)
    print(f"  ({S},{K}) eta={eta} c={c}: circuits = {circ}, initial gap-1 run r = {run1(g)}, E = {E:.6f}, floor = {Ef:.6f}, "
          f"E - floor = {E - Ef:.3e}, d_w has {d.bit_length()} bits, y = x_min/d_w has about {x0.bit_length() - d.bit_length()} bits")

if __name__ == "__main__":
    check_small_worlds()
    one_circuit_controls()
    print("many-circuit low-energy controls:")
    for args in ((65, 41, 0.3, 6), (485, 306, 0.2, 8), (485, 306, 0.05, 10), (485, 306, 0.5, 12), (24727, 15601, 0.1, 12)):
        many_circuit_control(*args)
