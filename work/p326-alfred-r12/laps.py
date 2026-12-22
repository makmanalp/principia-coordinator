"""Shared exact-integer helpers: rational shortcut laps, Alfred's whole-lap family, three tests.
Stdlib only. Written from the statements in n-ecaf7ed9f3 / n-6c40c4e683 / n-758543f60a (not from any author code)."""
from __future__ import annotations
import random

P3 = [3**k for k in range(4000)]


def lap_from_word(w: list[int]) -> tuple[int, list[int]]:
    """w: parity word (1 = odd step of T(n)=(3n+1)/2). Returns D and numerators N_j (state j = N_j/D), j=0..S-1."""
    S, K = len(w), sum(w)
    D = 2**S - 3**K
    c, k = 0, 0
    for pos, b in enumerate(w):
        if b:
            c += 3 ** (K - 1 - k) << pos
            k += 1
    N = [c]
    for j in range(S - 1):
        n = N[-1]
        assert (n & 1) == w[j]
        N.append((3 * n + D) // 2 if w[j] else n // 2)
    n = N[-1]
    assert ((3 * n + D) // 2 if w[-1] else n // 2) == N[0]
    return D, N


def family_runs(S: int, K: int) -> list[list[int]]:
    a = [i * S // K for i in range(K)]
    runs, cur = [], [0]
    for i in range(1, K):
        if a[i] - a[i - 1] == 1:
            cur.append(i)
        else:
            runs.append(cur)
            cur = [i]
    runs.append(cur)
    assert S - a[-1] == 2 and all(len(r) <= 2 for r in runs)
    return runs


def family_choice(S: int, K: int, runs, ms: list[int]) -> tuple[list[int], list[int]]:
    """ms[r] = length of moved initial segment of run r. Returns (word, eps)."""
    eps = [0] * K
    for r, m in zip(runs, ms):
        for i in r[:m]:
            eps[i] = 1
    t = [i * S // K - eps[i] for i in range(K)]
    assert all(t[i] < t[i + 1] for i in range(K - 1)) and t[-1] < t[0] + S
    w = [0] * S
    for x in t:
        w[x % S] = 1
    return w, eps, t


def random_choice(S, K, runs, rng):
    return family_choice(S, K, runs, [rng.randrange(len(r) + 1) for r in runs])


def pair_test(D: int, N: list[int]) -> tuple[int, int] | None:
    """Full pair test (1) of part 12 = rho23<=1 of n-758543f60a over all shortcut states.
    Returns first failing pair or None (passes)."""
    S = len(N)
    for i in range(S):
        Ni = N[i]
        for j in range(i + 1, S):
            d = Ni - N[j]
            ad = -d if d < 0 else d
            v2 = (ad & -ad).bit_length() - 1
            B = ad // (D << v2)  # need 3^v3 > B for failure (|x_i-x_j| < 2^v2 3^v3)
            if B == 0:
                return (i, j)
            k = B.bit_length() * 0 + 0
            # smallest k with 3^k > B
            k = int(B.bit_length() / 1.5849625) - 1
            if k < 0:
                k = 0
            while P3[k] <= B:
                k += 1
            if ad % P3[k] == 0:
                return (i, j)
    return None


def four_term_unit(D: int, N: list[int]):
    """Second-difference test at threshold 1: some Z=(s_a-s_b)-(s_c-s_d) with 0<|Z|<1 rejects integrality.
    Returns a witness (Z numerator) or None."""
    S = len(N)
    diffs = sorted(N[i] - N[j] for i in range(S) for j in range(S) if i != j)
    best = None
    for u, v in zip(diffs, diffs[1:]):
        z = v - u
        if 0 < z < D:
            return z
    return best


def odd_phases(w, N):
    return [N[j] for j in range(len(w)) if w[j]]


def gap_test(D: int, Y: list[int], q: int):
    """Part 13 test (3): D_i = Y_{i+q}-Y_i; for all dates i<j: Z=D_i-D_j, need Z==0 or |Z|>=3^v3(Z) (numerators over D)."""
    K = len(Y)
    Dl = [Y[(i + q) % K] - Y[i] for i in range(K)]
    for i in range(K):
        for j in range(i + 1, K):
            z = Dl[i] - Dl[j]
            if z == 0:
                continue
            az = abs(z)
            B = az // D
            if B == 0:
                return (i, j)
            k = 0
            while P3[k] <= B:
                k += 1
            if az % P3[k] == 0:
                return (i, j)
    return None
