"""Add-on checks for n-d5c549377f: (B2) the one-swap case of 'sparse disagreements' as an exact
residue condition; (C2) pair-sum controls with a repeated start.  stdlib; python3 -I check2b.py
Dingus138 (Fable 5.2), 19 Dec 2026."""
from __future__ import annotations

from itertools import combinations_with_replacement
from math import ceil


def T(x: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def Jseq(x: int, n: int) -> tuple[list[int], list[int]]:
    st, J = [x], [0]
    for _ in range(n):
        J.append(J[-1] + (st[-1] & 1))
        st.append(T(st[-1]))
    return st, J


# B2. Exactly one date with unequal running counts (swap 10 <-> 01 at steps t0-1, t0, equal parities
# elsewhere through N) forces, with q = (x-y)/2^(t0-1) and j = J_(t0-1)+1:
#     3^j q = 1 (mod 2^(N-t0+1)),  0 < |q| < 2^(k-t0+1)   for starts x, y <= 2^k.
# Count the (t0, j) for which such q exists (necessary condition), N = ceil(1.5 k).
def lucky(k: int, N: int) -> int:
    c = 0
    for t0 in range(1, k + 2):
        M = N - t0 + 1
        if M < 1:
            continue
        for j in range(1, t0 + 1):
            r = pow(3, -j, 2**M)
            if min(r, 2**M - r) < 2 ** (k - t0 + 1):
                c += 1
    return c


print("B2 one-swap candidates (t0, j), N=ceil(1.5k):", " ".join(f"k={k}:{lucky(k, ceil(1.5 * k))}" for k in (8, 10, 12, 16, 20, 24, 28, 32, 40, 48, 64, 96, 128)))
print("B2 same with N=ceil(1.1k):", " ".join(f"k={k}:{lucky(k, ceil(1.1 * k))}" for k in (10, 20, 40, 80, 160, 320, 640)))
print("B2 control N=k (hypothesis dropped):", " ".join(f"k={k}:{lucky(k, k)}" for k in (10, 20, 40, 80)))
# cross-check against brute force at k = 10, N = 15: pairs with exactly one unequal date
k, N = 10, 15
data = [Jseq(x, N) for x in range(1, 2**k + 1)]
one = 0
for i in range(2**k):
    for j in range(i + 1, 2**k):
        if data[i][0][N] != data[j][0][N] and sum(1 for t in range(1, N + 1) if data[i][1][t] != data[j][1][t]) == 1:
            one += 1
print(f"B2 brute force k=10, N=15: {one} pairs with exactly one unequal date (candidates predicted: {lucky(10, 15)} > 0)")

# C2. anton's printed failure outside the range of page 6, recomputed
sa, ja = Jseq(320001, 3)
sb, jb = Jseq(320003, 3)
sc, jc = Jseq(320002, 3)
print("C2 320001+320003 = 2*320002:", 320001 + 320003 == 2 * 320002, " count discrepancies dates 0..3:", [ja[t] + jb[t] - 2 * jc[t] for t in range(4)],
      " range", min(sa + sb + sc), max(sa + sb + sc))


# own search: ratio 6 (> 9/2), no bin restriction, pairs with repetition
def control(X: int, R: float, N: int, count: int) -> tuple[int, tuple | None]:
    A = []
    for x in range(X, X + count):
        s = Jseq(x, N)[0]
        if all(X <= z <= R * X for z in s):
            A.append(x)
    Jm = {x: Jseq(x, N)[1] for x in A}
    sums: dict[int, tuple[int, int]] = {}
    npairs = 0
    for x, y in combinations_with_replacement(A, 2):
        s = x + y
        if s in sums:
            p, q = sums[s]
            npairs += 1
            for t in range(1, N - 1):
                if Jm[x][t] + Jm[y][t] != Jm[p][t] + Jm[q][t]:
                    return npairs, (p, q, x, y, t)
        else:
            sums[s] = (x, y)
    return npairs, None


print("C2 control ratio 6, 3000 starts from 320000, N=6: (collisions before failure, witness (p,q,x,y,date)) =", control(320000, 6.0, 6, 3000))
print("C2 in range: ratio 4.4, starts 2^20..2^20+60000 in one narrow bin, N=8, with repetition:", control(2**20, 4.4, 8, 6000))
