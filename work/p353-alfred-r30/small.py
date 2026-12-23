"""Pandoro353: exhaustive test of part 30 (i)/(ii) in 3x+c form, all three-level words,
small K. Own code from the note's statement. Exact integers except the a-priori bound U
(float with a 1% safety margin, then checked against every real cycle)."""
import sys
from math import gcd, log, floor, ceil
from itertools import product


def bound_U(S: int, K: int) -> float:
    lam = S * log(2) - K * log(3)
    M0 = (3 * K + 1) * (1 + 1 / lam) / 12
    return 1.01 * 4 * (M0 * (2 ** (1 / K) - 1) + (3 * K + 1) / 12)


def words(S: int, K: int):
    """all gap words e (cyclic, sum S, e_i>=1) whose height profile vs the phase-0
    Christoffel template has max-min <= 2, enumerated by heights (min h = 0)."""
    b = [((i + 1) * S) // K - (i * S) // K for i in range(K)]
    for h in product(range(3), repeat=K):
        if min(h) != 0:
            continue
        e = [b[i] + h[i] - h[(i + 1) % K] for i in range(K)]
        if min(e) >= 1:
            yield e, list(h), b


def cycle_N(e, K):
    """N_i with x_i = c N_i / Delta for the word started at i (travel order)."""
    out = []
    for s in range(K):
        ee = e[s:] + e[:s]
        N, E = 0, 0
        for k in range(K):
            N += 3 ** (K - 1 - k) * 2**E
            E += ee[k]
        out.append(N)
    return out


def test_word(S, K, e, h, b, c, wrap_double=True, use_parity=True, nshift=0, two_sided=None):
    """sliding (n+1)-edge window test; returns (all_pass, glued D or None, n)."""
    Sinv = pow(S, -1, K)
    rank = [(i * S) % K for i in range(K)]
    tr = {rank[i]: i for i in range(K)}
    F = [2 ** (2 - h[i]) for i in range(K)]  # by travel index
    cF = []  # c at travel index i: F(rank+1) - F(rank), doubled across the wrap
    for i in range(K):
        j = rank[i]
        if j == K - 1:
            nxt = (2 if wrap_double else 1) * F[tr[0]]
        else:
            nxt = F[tr[j + 1]]
        cF.append(nxt - F[i])
    U = c * bound_U(S, K)
    if two_sided is None:
        two_sided = c != 1  # positivity of D is the d=1 step (|cF|<=3 sign argument)
    L = 1.01 * c * (3 * K + 1) / 3 if two_sided else 0.0
    n = 1
    while 3**n <= U + L:
        n += 1
    n += nshift
    m = 3**n
    lim = [U * 2 ** (rank[i] / K) for i in range(K)]
    lo = [-L * 2 ** (rank[i] / K) for i in range(K)]
    D = [None] * K
    ok = True
    for s in range(K):
        v = s + n + 1  # vertex index (travel, mod K)
        r = 0
        for k in range(s + 1, v):
            kk = k % K
            r = (3 * r + c * cF[kk]) * pow(2, -b[kk], m) % m
        vv = v % K
        par = cF[vv] % 2
        r0 = r - ((r - int(lo[vv]) + m - 1) // m) * m if lo[vv] < 0 else r
        cand = [x for x in range(r0, int(lim[vv]) + 1, m) if lo[vv] < x < lim[vv] and x != 0 and (not use_parity or x % 2 == par)]
        if len(cand) != 1:
            ok = False
            if len(cand) > 1:
                return None, None, n  # non-unique: uniqueness claim broken
            break
        d = cand[0]
        vals = {vv: d}
        good = True
        for k in range(v - 1, s - 1, -1):
            kk = k % K
            num = 2 ** b[kk] * d - c * cF[kk]
            if num % 3:
                good = False
                break
            d = num // 3
            if not (lo[kk] < d < lim[kk]) or d == 0 or (use_parity and d % 2 != cF[kk] % 2):
                good = False
                break
            if kk in vals and vals[kk] != d:
                good = False
                break
            vals[kk] = d
        if not good:
            ok = False
            break
        for kk, d in vals.items():
            if D[kk] is not None and D[kk] != d:
                ok = False
            D[kk] = d
        if not ok:
            break
    return ok, (D if ok else None), n


def main(Kmax: int, worlds):
    tot = dis = 0
    stats = {}
    maxratio = 0.0
    global negs
    negs = set()
    for K in range(2, Kmax + 1):
        for S in range(ceil(K * log(3) / log(2)), 2 * K):
            if gcd(S, K) != 1 or not (3**K < 2**S < 4**K):
                continue
            Delta = 2**S - 3**K
            for e, h, b in words(S, K):
                Ns = cycle_N(e, K)
                g = gcd(Ns[0], Delta)
                d0 = Delta // g
                for c in list(worlds) + [d0]:
                    integral = (c * Ns[0]) % Delta == 0
                    ok, D, n = test_word(S, K, e, h, b, c)
                    tot += 1
                    if ok is None:
                        print("NONUNIQUE", S, K, e, c)
                        dis += 1
                        continue
                    if ok != integral:
                        dis += 1
                        print("DISAGREE", S, K, e, h, c, ok, integral)
                    key = (c if c in worlds else "own")
                    st = stats.setdefault(key, [0, 0])
                    st[0] += 1
                    st[1] += ok
                    if ok:
                        # glued D must equal (A-I)Y_rat, Y by rank
                        rank = [(i * S) % K for i in range(K)]
                        Y = [0] * K
                        for i in range(K):
                            Y[rank[i]] = 2 ** (2 - h[i]) * c * Ns[i] // Delta
                        Drat = [Y[j + 1] - Y[j] for j in range(K - 1)] + [2 * Y[0] - Y[K - 1]]
                        Dg = [D[(pow(S, -1, K) * j) % K] for j in range(K)]
                        assert Dg == Drat, (S, K, e, c)
                        U = c * bound_U(S, K) / 1.01
                        if min(Drat) < 0:
                            negs.add((S, K, tuple(e), c))
                        maxratio = max(maxratio, max(Drat[j] / (U * 2 ** (j / K)) for j in range(K)))
    print("tests", tot, "disagreements/nonunique", dis)
    for k, v in stats.items():
        print(" world", k, ": words", v[0], "all-windows-pass", v[1])
    print("passing (word,world) with some D_j<0 (positivity fails off d=1):", len(negs), sorted(negs)[:3])
    print("max D_j/(U 2^u) over passing (real) cycles:", round(maxratio, 4))


if __name__ == "__main__":
    main(int(sys.argv[1]), [1, 5, 7, 11, 13, 23])
