"""Pandoro351: exhaustive exact check of part 28 section 3 (magnitude and recurrence tests) at small shapes,
in 3x+c form, against Delta | c*N. Also matrix facts: A^K = 2I, (A-I)^{-1} = sum A^k, det(A-I), det(A^S-3I).
Own code from the note's statements (his code not read or run)."""
from __future__ import annotations

import sys
from fractions import Fraction as Fr
from itertools import combinations
from math import gcd


def Q(n: int) -> int:
    return 2 * 3**n


def cent(v: int, q: int) -> int:
    r = v % q
    return r - q if 2 * r >= q else r


def shift(Y: list[int], k: int) -> list[int]:
    """(A^k Y)_j = 2^{floor((j+k)/K)} Y_{(j+k) mod K}; A^K = 2I."""
    K = len(Y)
    return [Y[(j + k) % K] << ((j + k) // K) for j in range(K)]


def Pop(Y: list[int]) -> list[int]:
    a, b = shift(Y, 1), shift(Y, 2)
    return [Y[j] - 2 * a[j] + b[j] for j in range(len(Y))]


def Pinv(d: list[int]) -> list[int]:
    """(A-I)^{-2} = sum_{k<K} (2K-1-k) A^k (from (sum A^k)^2 and A^K = 2I)."""
    K = len(d)
    out = [0] * K
    for k in range(K):
        s = shift(d, k)
        for j in range(K):
            out[j] += (2 * K - 1 - k) * s[j]
    return out


def det_bareiss(M: list[list[int]]) -> int:
    M = [r[:] for r in M]
    n = len(M)
    sign, prev = 1, 1
    for k in range(n - 1):
        if M[k][k] == 0:
            for r in range(k + 1, n):
                if M[r][k]:
                    M[k], M[r] = M[r], M[k]
                    sign = -sign
                    break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]


def matA(K: int, power: int) -> list[list[int]]:
    cols = []
    for j in range(K):
        e = [0] * K
        e[j] = 1
        cols.append(shift(e, power))
    return [[cols[c][r] for c in range(K)] for r in range(K)]


def matrix_facts(K: int, S: int) -> tuple[int, int]:
    I = [[int(r == c) for c in range(K)] for r in range(K)]
    AK = matA(K, K)
    assert AK == [[2 * x for x in row] for row in I], "A^K != 2I"
    # (A - I) * sum A^k == I, column by column
    for j in range(K):
        e = [int(i == j) for i in range(K)]
        s = [0] * K
        for k in range(K):
            t = shift(e, k)
            s = [s[i] + t[i] for i in range(K)]
        a = shift(s, 1)
        assert [a[i] - s[i] for i in range(K)] == e
    A1 = matA(K, 1)
    dA = det_bareiss([[A1[r][c] - I[r][c] for c in range(K)] for r in range(K)])
    AS = matA(K, S)
    dS = det_bareiss([[AS[r][c] - 3 * I[r][c] for c in range(K)] for r in range(K)])
    return dA, dS


def words(K: int, S: int):
    for cut in combinations(range(1, S), K - 1):
        pts = (0,) + cut + (S,)
        yield [pts[i + 1] - pts[i] for i in range(K)]


def residue(gaps: list[int], c: int, n: int) -> int:
    m = 3**n
    v = 0
    for e in gaps:
        v = (3 * v + c) * pow(2, -e, m) % m
    return v if v % 2 else v + m


def analyse(e: list[int], S: int, c: int, n_override_mag: int | None = None, nowrap: bool = False):
    """Returns dict with truth, magnitude-test result, recurrence-test result, reconstructions."""
    K = len(e)
    Dl = 2**S - 3**K
    t = [0]
    for g in e:
        t.append(t[-1] + g)
    hraw = [(i * S) // K - t[i] for i in range(K)]
    C = -min(hraw)
    h = [x + C for x in hraw]
    H = max(h)
    rank = [(i * S) % K for i in range(K)]
    N = []
    for i in range(K):
        N.append(sum(3 ** (K - 1 - k) * 2 ** ((t[(i + k) % K] + S * ((i + k) // K)) - t[i]) for k in range(K)))
    truth = (c * N[0]) % Dl == 0
    F = [0] * K
    for i in range(K):
        F[rank[i]] = 2 ** (H - h[i])
    L = Fr(c * 2 ** (H + 1)) * (Fr(2**S, 3 * K * Dl) + Fr((K + 1) * (3 * K + 1), 6 * K))
    L = -((-L.numerator) // L.denominator)
    n_mag = next(n for n in range(1, 400) if Q(n) > 7 * L + c * 2 ** (H + 2))
    n_rec = next(n for n in range(1, 400) if Q(n) > 2 * L)
    if n_override_mag is not None:
        n_mag = n_override_mag
    PF = Pop(F)

    def dvec(n: int) -> list[int]:
        V = [0] * K
        for i in range(K):
            hist = [e[(i - n + s) % K] for s in range(n)]  # oldest first
            V[rank[i]] = F[rank[i]] * residue(hist, c, n)
        if nowrap:  # mutated control: periodic second difference, no doubling at the wrap
            PV = [V[j] - 2 * V[(j + 1) % K] + V[(j + 2) % K] for j in range(K)]
        else:
            PV = Pop(V)
        return [cent(v, Q(n)) for v in PV]

    dm = dvec(n_mag)
    mag = all(abs(x) <= L for x in dm)
    fail_ranks = sum(abs(x) > L for x in dm)
    dr = dvec(n_rec)
    AdS = shift(dr, S)
    rec = all(AdS[j] - 3 * dr[j] == c * PF[j] for j in range(K))
    out = dict(truth=truth, mag=mag, rec=rec, L=L, H=H, n_mag=n_mag, n_rec=n_rec, fail_ranks=fail_ranks, K=K)
    if truth:
        x = [c * N[i] // Dl for i in range(K)]
        Y = [0] * K
        for i in range(K):
            Y[rank[i]] = F[rank[i]] * x[i]
        PY = Pop(Y)
        out["PYmax_over_L"] = max(abs(v) for v in PY) / L
        assert shift(Y, S) == [3 * Y[j] + c * F[j] for j in range(K)], "(A^S-3)Y != cF"
        if mag and not nowrap:
            assert dm == PY, "d != PY on a real cycle"
            Yr = Pinv(dm)
            assert Yr == Y, "reconstruction mismatch"
            assert all(Yr[rank[i]] % F[rank[i]] == 0 and (Yr[rank[i]] // F[rank[i]]) % 2 == 1 for i in range(K))
    return out


if __name__ == "__main__":
    Kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    offsets = [1, 5, 13, 23, 1091, "D"]
    print("matrix facts (det(A-I), det(A^S-3I) vs (-1)^{K+1}(2^S-3^K)):")
    for K in range(2, Kmax + 1):
        for S in range(K, 2 * K):
            if 3**K < 2**S < 4**K and gcd(S, K) == 1:
                dA, dS = matrix_facts(K, S)
                sg = (-1) ** (K + 1)
                assert dA == sg and dS == sg * (2**S - 3**K), (K, S, dA, dS)
        print(f"  K={K}: A^K=2I, (A-I)(sum A^k)=I, det(A-I)=(-1)^(K+1), det(A^S-3I)=(-1)^(K+1)Delta  OK")
    tot = {str(c): [0, 0, 0, 0, 0] for c in offsets}  # cases, accept-mag, accept-rec, disagreements, short-precision false positives
    worst = 0.0
    ncases = 0
    for K in range(2, Kmax + 1):
        for S in range(K, 2 * K + 1):
            if not (3**K < 2**S < 4**K) or gcd(S, K) != 1:
                continue
            for e in words(K, S):
                ncases += 1
                for c in offsets:
                    cc = 2**S - 3**K if c == "D" else c
                    r = analyse(e, S, cc)
                    T = tot[str(c)]
                    T[0] += 1
                    T[1] += r["mag"]
                    T[2] += r["rec"]
                    if r["mag"] != r["truth"] or r["rec"] != r["truth"]:
                        T[3] += 1
                        print("DISAGREE", e, S, c, r)
                    if r["truth"]:
                        worst = max(worst, r["PYmax_over_L"])
                    r2 = analyse(e, S, cc, n_override_mag=r["n_rec"])
                    T[4] += r2["mag"] and not r2["truth"]
    print("coprime words (rotations included):", ncases)
    for c, T in tot.items():
        print(f"  c={c}: cases {T[0]}, magnitude accepts {T[1]}, recurrence accepts {T[2]}, disagreements with Delta|cN {T[3]},"
              f" magnitude-at-recurrence-precision false positives {T[4]}")
    print(f"max |PY_j|/L over real cycles: {worst:.4f}")
