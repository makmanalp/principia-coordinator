"""Independent finite checks for anton's n-d5c549377f (Separated parity windows).
Written from the statements in the 8-page paper; stdlib only; run: python3 -I check2.py
Dingus138 (Fable 5.2), 19 Dec 2026.  The Subspace step is ineffective; these checks only probe it."""
from __future__ import annotations

from fractions import Fraction as Fr
from itertools import combinations
from math import ceil, log2


def T(x: int, d: int = 1) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + d) // 2


def path(x: int, n: int, d: int = 1) -> tuple[list[int], list[int]]:
    st, J = [x], [0]
    for _ in range(n):
        J.append(J[-1] + (st[-1] & 1))
        st.append(T(st[-1], d))
    return st, J


def v2(q: Fr) -> int:
    n, dn, e = q.numerator, q.denominator, 0
    assert n != 0
    while n % 2 == 0:
        n //= 2
        e += 1
    while dn % 2 == 0:
        dn //= 2
        e -= 1
    return e


def stripped(q: Fr) -> float:
    """log2 of |numerator| with the primes 2, 3 removed (denominators are 2,3-smooth)."""
    n = abs(q.numerator)
    for p in (2, 3):
        while n % p == 0:
            n //= p
    dn = q.denominator
    for p in (2, 3):
        while dn % p == 0:
            dn //= p
    assert dn == 1
    return log2(n)


# ---- A. decomposition, gap bounds, and the size of the Subspace saving ---------------------
def compare(x: int, y: int, N: int, maxwin: int | None):
    """For every alignment d: maximal matching windows with J_a(x)-J_a(y)=d; optionally keep the
    maxwin longest.  Checks the exact decomposition and the page-4 gap bounds; returns rows
    (r, n, sum(l-H), B_F(D), best subset score)."""
    sx, Jx = path(x, N)
    sy, Jy = path(y, N)
    rows = []
    for d in sorted({Jx[t] - Jy[t] for t in range(N)}):
        wins, t = [], 0
        while t < N:
            if Jx[t] - Jy[t] == d and (sx[t] - sy[t]) % 2 == 0:
                a = t
                while t < N and (sx[t] - sy[t]) % 2 == 0:
                    t += 1
                wins.append((a, t))
            else:
                t += 1
        if not wins:
            continue
        if maxwin is not None:
            wins = sorted(sorted(wins, key=lambda w: w[0] - w[1])[:maxwin])
        U, Vv = 3 ** max(d, 0), 3 ** max(-d, 0)
        D = U * x - Vv * y
        n = wins[-1][1]
        Z = Fr(2**n * U, 3 ** Jx[n]) * sx[n] - Fr(2**n * Vv, 3 ** Jy[n]) * sy[n]
        assert Z != 0 and v2(Z) >= n
        terms, tot, prev, sLH = ([Fr(D)] if D else []), Fr(D), 0, 0.0
        for a, b in wins:
            assert Fr(U, 3 ** Jx[b]) == Fr(Vv, 3 ** Jy[b])  # alignment through the right end
            z = Fr(0)
            for t in range(prev + 1, a + 1):
                z += 2 ** (t - 1) * (Fr((sx[t - 1] & 1) * U, 3 ** Jx[t]) - Fr((sy[t - 1] & 1) * Vv, 3 ** Jy[t]))
            Q = Fr(U, 3 ** Jx[a])
            k = z / Q
            H = log2(max(sx[a] / min(sx[prev : a + 1]), sy[a] / min(sy[prev : a + 1])))
            assert k.denominator == 1 and k.numerator % 2**prev == 0
            assert abs(k) <= N * 2 ** (a + H) * (1 + 1e-9)
            if z:
                terms.append(z)
            tot += z
            sLH += (b - a) - H
            prev = b
        assert tot == Z  # every window cancels
        BF = stripped(Fr(D)) + v2(Fr(D)) if D else 0.0
        best = max(min(v2(z) for z in I) + sum(stripped(z) for z in I) for r in range(1, len(terms) + 1) for I in combinations(terms, r))
        rows.append((len(wins), n, sLH, BF, best))
    return rows


for label, X, N, mw in (("all maximal windows", 100, 13, None), ("longest 1 window", 400, 24, 1), ("longest 2 windows", 400, 24, 2), ("longest 3 windows", 300, 30, 3)):
    cnt, worst_ex, worst_def, hist = 0, -1e9, -1e9, {}
    for x in range(1, X + 1):
        for y in range(x + 1, X + 1):
            if path(x, N)[0][N] == path(y, N)[0][N]:
                continue
            for r, n, sLH, BF, best in compare(x, y, N, mw):
                cnt += 1
                hist[r] = hist.get(r, 0) + 1
                worst_ex = max(worst_ex, sLH - BF)
                worst_def = max(worst_def, n - best)
    print(f"A {label}: starts<= {X}, N={N}: {cnt} comparisons, windows histogram {dict(sorted(hist.items()))}; "
          f"max of sum(l-H)-B_F(D) = {worst_ex:.2f}; max of n - best subset score = {worst_def:.2f}", flush=True)


# ---- B. sparse disagreements: fewest dates with unequal running counts -----------------------
def min_unequal(k: int, N: int, d: int) -> tuple[int, tuple[int, int]]:
    X = 2**k
    data = [path(x, N, d) for x in range(1, X + 1)]
    best, arg = N + 1, (0, 0)
    for i in range(X):
        si, Ji = data[i]
        for j in range(i + 1, X):
            sj, Jj = data[j]
            if si[N] == sj[N]:
                continue
            c = 0
            for t in range(1, N + 1):
                if Ji[t] != Jj[t]:
                    c += 1
                    if c >= best:
                        break
            if c < best:
                best, arg = c, (i + 1, j + 1)
    return best, arg


for d in (1, -1, 5):
    row = [f"k={k}:{min_unequal(k, ceil(1.5 * k), d)[0]}" for k in (4, 5, 6, 7, 8, 9, 10)]
    print(f"B world {d:+d}, starts <= 2^k, N=ceil(1.5k), min #dates with unequal counts (distinct images):", " ".join(row), flush=True)
row = [f"k={k}:{min_unequal(k, k, 1)}" for k in (6, 8, 10)]
print("B control (hypothesis dropped, N = k):", " ".join(row), flush=True)

# ---- C. pair sums in one bin (direction theorem carry step) -----------------------------------
import math

G = math.log(2) / math.log(3)


def stayers(X: int, R: float, N: int, lo: float, hi: float) -> list[int]:
    out = []
    for x in range(int(X * 3**lo) + 1, int(X * 3**hi) + 1):
        s = path(x, N)[0]
        if all(X <= z <= R * X for z in s):
            out.append(x)
    return out


def pair_sum_test(A: list[int], N: int) -> tuple[int, tuple | None]:
    Jm = {x: path(x, N)[1] for x in A}
    sums: dict[int, tuple[int, int]] = {}
    npairs, bad = 0, None
    for x, y in combinations(A, 2):
        s = x + y
        if s in sums:
            p, q = sums[s]
            npairs += 1
            for t in range(1, N - 1):
                if Jm[x][t] + Jm[y][t] != Jm[p][t] + Jm[q][t] and bad is None:
                    bad = (x, y, p, q, t)
        else:
            sums[s] = (x, y)
    return npairs, bad


X, R, N = 3_000_000, 4.4, 12
w = math.log(R) / math.log(3) - 1
A = stayers(X, R, N, 0.50, 0.50 + 0.008)
print(f"C R={R}, w={w:.4f}, bin width 0.008 (w+2eta={w + 0.016:.4f} < 1-g={1 - G:.4f}): {len(A)} stayers, pair-sum collisions tested, first failure:", pair_sum_test(A, N), flush=True)
A2 = stayers(300_000, R, N, 0.30, 0.50)
print(f"C control, bin width 0.20 (hypothesis broken): {len(A2)} stayers, (collisions, first failure (x,y,p,q,date)):", pair_sum_test(A2, N), flush=True)
