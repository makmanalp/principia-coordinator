"""Pandoro351: zero propagation of delta = (PY) along travel order and the defect-cluster rule.
delta_i = (PY)_{rank i}, f_i = (PF)_{rank i}, b_i Christoffel exponents: 2^{b_i} delta_{i+1} = 3 delta_i + c f_i.
(Z3) f = 0 on [k-r, k-1], 3^r > L  =>  delta_k = 0.   (Z2) f = 0 on [k, k+r-1], 2^{B_r} > L  =>  delta_k = 0.
Check on real cycles (non-vacuous firing counts), apply as an exclusion to d=1 readings of impostors."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from math import gcd
from small import Pop, analyse, words
from controls import cycle_data, primitive_c


def deltas(e, S, c):
    K = len(e)
    t, h, H, rank, F = cycle_data(e, S, c)
    PF = Pop(F)
    f = [PF[rank[i]] for i in range(K)]
    b = [((i + 1) * S) // K - (i * S) // K for i in range(K)]
    return f, b, rank


def zeros_forced(f, b, L):
    """indices k where (Z3) or (Z2) forces delta_k = 0 (cyclic, run lengths < K)."""
    K = len(f)
    forced = set()
    for k in range(K):
        r, ok = 0, True
        while 3**r <= L:
            r += 1
        if r < K and all(f[(k - s) % K] == 0 for s in range(1, r + 1)):
            forced.add(k)
        B, r = 0, 0
        while 2**B <= L and r < K:
            if f[(k + r) % K] != 0:
                break
            B += b[(k + r) % K]
            r += 1
        if 2**B > L and r < K:
            forced.add(k)
    return forced


def cluster_violation(f, b, L):
    """returns k if forced zeros at k and k' (next forced zero) give a nonzero cluster sum."""
    K = len(f)
    Z = sorted(zeros_forced(f, b, L))
    if len(Z) < 1:
        return None
    for a_i, k in enumerate(Z):
        k2 = Z[(a_i + 1) % len(Z)]
        g = (k2 - k) % K or K
        acc, B = 0, 0
        for s in range(g):  # sum_{s<g} 3^{g-1-s} 2^{B_s} f_{k+s}
            acc = 3 * acc + (2**B) * f[(k + s) % K]
            B += b[(k + s) % K]
        if acc != 0:
            return (k, k2, acc)
    return None


if __name__ == "__main__":
    fired = real = 0
    imp = imp_ex = 0
    for K in range(3, 11):
        for S in range(K, 2 * K + 1):
            if not (3**K < 2**S < 4**K) or gcd(S, K) != 1:
                continue
            for e in words(K, S):
                c = primitive_c(e, S)
                if c >= 400:
                    continue
                real += 1
                r = analyse(e, S, c)
                f, b, rank = deltas(e, S, c)
                # actual deltas
                t, h, H, rank, F = cycle_data(e, S, c)
                D = 2**S - 3**K
                N = [sum(3 ** (K - 1 - k) * 2 ** (t[(i + k) % K] + S * ((i + k) // K) - t[i]) for k in range(K)) for i in range(K)]
                Y = [0] * K
                for i in range(K):
                    Y[rank[i]] = F[rank[i]] * (c * N[i] // D)
                PY = Pop(Y)
                delta = [PY[rank[i]] for i in range(K)]
                Lmax = max(abs(x) for x in delta)  # use his L (valid bound) for the rule
                zf = zeros_forced(f, b, r["L"])
                fired += len(zf)
                assert all(delta[k] == 0 for k in zf), ("Z rule fails on a real cycle", e, S, c)
                assert cluster_violation(f, b, r["L"]) is None
                if c > 1:
                    r1 = analyse(e, S, 1)
                    imp += 1
                    if cluster_violation(f, b, r1["L"]) is not None:
                        imp_ex += 1
    print(f"real primitive cycles K<=10, d<400 (rotations): {real}; forced zeros fired {fired} times, all delta=0; cluster sums all 0")
    print(f"d=1 readings of the {imp} impostors: cluster rule (heights only, L for d=1) excludes {imp_ex}")
    for K, S, name in [(306, 485, "Knight (485,306)"), (41, 65, "balanced (65,41)")]:
        e = [((i + 1) * S) // K - (i * S) // K for i in range(K)]
        f, b, rank = deltas(e, S, 1)
        r1 = analyse(e, S, 1)
        rD = analyse(e, S, 2**S - 3**K)
        print(f"{name}: nonzero f at travel indices {[i for i in range(K) if f[i]]} values {[f[i] for i in range(K) if f[i]]};"
              f" d=1 cluster violation {cluster_violation(f, b, r1['L'])}; own world (d=Delta) violation {cluster_violation(f, b, rD['L'])}")
    # H=2 non-wrap f values and divisibility
    vals = sorted({a - 2 * m + cc for a in (1, 2, 4) for m in (1, 2, 4) for cc in (1, 2, 4)})
    print("H=2 non-wrap f values:", vals)
    Kb, Sb = 205632218873398596256, 325919355854421968365
    print("example: m = S^{-1} mod K =", pow(Sb, -1, Kb), "; 3^44 > 4K+160:", 3**44 > 4 * Kb + 160, "; 3^43 > L:", 3**43 > 4 * Kb + 160,
          "; 2^71 > L:", 2**71 > 4 * Kb + 160, "; 2^69 > L:", 2**69 > 4 * Kb + 160, "; floor(45 sigma) =", 45 * Sb // Kb, "floor(44 sigma) =", 44 * Sb // Kb)
