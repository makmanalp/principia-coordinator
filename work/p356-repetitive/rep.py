"""Repeat inequality (W) on cyclic T-parity words: exact levels, G(w), complexity counts.

Pandoro356, part think-b2bef6ea3717. Stdlib only. Own code, written from the statements
in the note (not from anyone's proof code).

Conventions. A cycle of T_d (T(x) = x/2 or (3x+d)/2) is read from its minimum X_0; v[t] = X_t mod 2,
S = len(v), K = sum(v), level A_t = k_t*log2(3) - t with k_t = #ones in v[0:t), lam = S - K*log2(3).
G(v) = max over t != t' (mod S) of lcp(rot_t, rot_t') - max(A_t, A_t').
Claim checked: in any world d > 0 with integer cycle, G(v) < mu_X := log2(X_0) + lam.
At d = 1 (y = X/d) the same statement with mu_y = log2(X_0/d) + lam is what a 3x+1 cycle needs.
"""

from __future__ import annotations

import bisect
import math
import random
import sys

LOG3 = math.log2(3)
KAPPA = LOG3 - 1
GAMMA = LOG3 / KAPPA  # 2.7095...


def step(x: int, d: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + d) // 2


def word_from_gaps(e: list[int]) -> list[int]:
    v: list[int] = []
    for g in e:
        v.append(1)
        v.extend([0] * (g - 1))
    return v


def cycle_in_own_world(v: list[int]) -> tuple[int, list[int]]:
    """World d_w = D/gcd and the integer cycle X_t (t = 0..S-1) whose parity word is v (rotation as given)."""
    S, K = len(v), sum(v)
    D = 2**S - 3**K
    assert D > 0
    b = 0
    for t, bit in enumerate(v):
        if bit:
            b = 3 * b + 2**t
    xs = [b]
    x = b
    for t in range(S):
        assert x % 2 == v[t], "parity mismatch"
        x = step(x, D)
        xs.append(x)
    assert xs[-1] == xs[0]
    xs = xs[:-1]
    g = D
    for x in xs:
        g = math.gcd(g, x)
    return D // g, [x // g for x in xs]


def levels(v: list[int]) -> list[float]:
    A, k = [], 0
    for t, bit in enumerate(v):
        A.append(k * LOG3 - t)
        k += bit
    return A


def cyclic_sa_lcp(v: list[int]) -> tuple[list[int], list[int], list[int]]:
    """Sorted rotations (prefix doubling), rank, and lcp between sorted neighbours (capped at S)."""
    S = len(v)
    rank = v[:]
    sa = list(range(S))
    k = 1
    while True:
        key = [(rank[i], rank[(i + k) % S]) for i in range(S)]
        sa.sort(key=lambda i: key[i])
        new = [0] * S
        for j in range(1, S):
            new[sa[j]] = new[sa[j - 1]] + (key[sa[j]] != key[sa[j - 1]])
        rank = new
        if new[sa[-1]] == S - 1 or k >= S:
            break
        k *= 2
    # Kasai on the doubled word, lcp capped at S
    w = v + v
    lcp = [0] * S  # lcp[j] = lcp(sa[j-1], sa[j])
    h = 0
    for i in range(S):
        r = rank[i]
        if r == 0:
            h = 0
            continue
        j = sa[r - 1]
        while h < S and w[i + h] == w[j + h]:
            h += 1
        lcp[r] = h
        if h > 0:
            h -= 1
    return sa, rank, lcp


class RMQ:
    def __init__(self, a: list[int]) -> None:
        self.t = [a[:]]
        j = 1
        while (1 << j) <= len(a):
            p = self.t[-1]
            h = 1 << (j - 1)
            self.t.append([min(p[i], p[i + h]) for i in range(len(a) - (1 << j) + 1)])
            j += 1

    def q(self, lo: int, hi: int) -> int:  # min a[lo..hi], lo <= hi
        j = (hi - lo + 1).bit_length() - 1
        return min(self.t[j][lo], self.t[j][hi - (1 << j) + 1])


def G_of(v: list[int], A: list[float] | None = None) -> tuple[float, tuple[int, int, int]]:
    """G(v) and a witness (t, t', L) attaining it."""
    S = len(v)
    if A is None:
        A = levels(v)
    sa, rank, lcp = cyclic_sa_lcp(v)
    rmq = RMQ(lcp)
    order = sorted(range(S), key=lambda t: A[t])
    ins: list[int] = []
    best, wit = -math.inf, (-1, -1, -1)
    for t in order:
        r = rank[t]
        p = bisect.bisect_left(ins, r)
        for nb in (p - 1, p):
            if 0 <= nb < len(ins):
                r2 = ins[nb]
                lo, hi = min(r, r2) + 1, max(r, r2)
                L = rmq.q(lo, hi)
                if L - A[t] > best:
                    best, wit = L - A[t], (sa[r2], t, L)
        ins.insert(p, r)
    return best, wit


def complexity(lcp: list[int], L: int) -> int:
    return 1 + sum(1 for j in range(1, len(lcp)) if lcp[j] < L)


def check_cycle(v: list[int], X: list[int], d: int, label: str, verbose: bool = True) -> dict[str, object]:
    """All checks on one integer cycle of world d (X read from its minimum, v its parity word)."""
    S, K = len(v), sum(v)
    assert X[0] == min(X)
    A = levels(v)
    lam = S - K * LOG3
    m = X[0]
    # exact sandwich: 3^k_t m <= 2^t X_t  and  3^(K-k_t) X_t <= 2^(S-t) m
    k = 0
    for t in range(S):
        assert 3**k * m <= 2**t * X[t], (label, "lower sandwich", t)
        assert 3 ** (K - k) * X[t] <= 2 ** (S - t) * m, (label, "upper sandwich", t)
        k += v[t]
    G, wit = G_of(v, A)
    t1, t2, L = wit
    assert (X[t1] - X[t2]) % (2**L) == 0, (label, "repeat congruence fails")
    mu_X = math.log2(m) + lam
    mu_y = math.log2(m / d) + lam if d > 1 else mu_X
    # count lemma |Z_H| >= min(S, H/kappa + H - 1) and complexity bound at every L (world scale)
    sa, rank, lcp = cyclic_sa_lcp(v)
    Asorted = sorted(A)
    for H10 in range(1, int(10 * (max(A) + 2))):
        H = H10 / 10
        Z = bisect.bisect_left(Asorted, H)
        assert Z >= min(S, H / KAPPA + H - 1), (label, "count lemma", H, Z)
    worstG = math.inf
    for L in range(1, S):
        Z = bisect.bisect_left(Asorted, L - mu_X)
        pv = complexity(lcp, L) if L < 200 or L % 50 == 0 else None
        if pv is not None:
            worstG = min(worstG, pv - min(S, GAMMA * (L - mu_X) - 1))
            assert pv >= Z
    out = {
        "label": label, "S": S, "K": K, "d_bits": round(math.log2(d), 1) if d > 1 else 0,
        "log2_m": round(math.log2(m), 2), "lam": round(lam, 4), "G": round(G, 3), "wit": wit,
        "mu_X": round(mu_X, 3), "world_ok": G < mu_X, "mu_y": round(mu_y, 3), "d1_ok": G < mu_y,
        "min_slack_pv_vs_gammabound": round(worstG, 2),
    }
    if verbose:
        print(out)
    return out


def all_cycles(d: int, bound: int) -> list[tuple[list[int], list[int]]]:
    """Positive cycles of T_d with an odd start below bound (each once, read from its minimum)."""
    seen: set[int] = set()
    res = []
    for x0 in range(1, bound, 2):
        if math.gcd(x0, d) != 1 and d != 1:
            pass
        x, orbit = x0, {}
        for i in range(20000):
            if x in orbit or x in seen:
                break
            orbit[x] = i
            x = step(x, d)
        if x in orbit and x not in seen:
            cyc = [x]
            y = step(x, d)
            while y != x:
                cyc.append(y)
                y = step(y, d)
            seen.update(cyc)
            mn = cyc.index(min(cyc))
            cyc = cyc[mn:] + cyc[:mn]
            res.append(([c % 2 for c in cyc], cyc))
        seen.update(orbit)
    return res


def beatty_gaps(a: float, c: float, K: int, S: int) -> list[int]:
    delta = [max(0, math.floor(a * j - c)) for j in range(K)]
    s = [j + delta[j] for j in range(K)]
    return [s[j + 1] - s[j] for j in range(K - 1)] + [S - s[K - 1]]


if __name__ == "__main__":
    what = sys.argv[1] if len(sys.argv) > 1 else "worlds"
    if what == "worlds":
        n_ok = n_all = 0
        for d in [1, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59, 61, 65, 67, 71, 73,
                  77, 79, 83, 85, 89, 91, 95, 97, 101, 103, 107, 109, 113, 115, 119, 121, 125, 127, 131, 133, 137, 139,
                  143, 145, 149, 151, 155, 157, 161, 163, 167, 169, 173, 175, 179, 181, 185, 187, 191, 193, 197, 199]:
            for v, X in all_cycles(d, 60 * d + 3000):
                if len(v) < 2:
                    continue
                o = check_cycle(v, X, d, f"w{d}:{X[0]}", verbose=False)
                n_all += 1
                n_ok += bool(o["world_ok"])
        print("cycles checked", n_all, "world statement G < mu_X holds on", n_ok)
