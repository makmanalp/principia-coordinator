"""Pandoro353: replay of part 31 (n-95eeb6d84f) four-correction endpoint tests, own code
(meet-in-the-middle with interval queries). Reports least residue >= 4K at each end."""
from bisect import bisect_left
K = 205632218873398596256
S = 325919355854421968365
LO = 4 * K

def least(terms, m):
    one = sorted({t % m for t in terms} | {0})
    A = sorted({(x + y) % m for i, x in enumerate(one) for y in one[i:]})
    best = None
    for a in A:
        t = (LO - a) % m
        k = bisect_left(A, t)
        gap = (A[k] - t) if k < len(A) else (A[0] - t + m)
        if best is None or gap < best: best = gap
    return LO + best

def ends(B, alph, n):
    m2, m3 = 2 ** B[n], 3 ** n
    i3 = pow(3, -1, m2); i2 = pow(2, -B[n], m3)
    ini = [-(2 ** B[t]) * pow(i3, 1 + t, m2) * f for t in range(n) for f in alph[t]]
    ter = [3 ** (n - 1 - t) * 2 ** B[t] * i2 * f for t in range(n) for f in alph[t]]
    return least(ini, m2), least(ter, m3)

# row 66: cells of starting rank r with constant B_t = floor((r+tS)/K), t<=66
n = 66
cuts = sorted({(-t * S) % K for t in range(n + 1)})
base = [-3, -2, -1, 1, 2, 3]
mi = mt = None
for ci, lo in enumerate(cuts):
    hi = cuts[ci + 1] - 1 if ci + 1 < len(cuts) else K - 1
    B = [(lo + t * S) // K for t in range(n + 1)]
    assert B == [(hi + t * S) // K for t in range(n + 1)]
    alph = [list(base) for _ in range(n)]
    for t in range(n):
        if (hi + t * S) % K == K - 1:
            alph[t] += [4, 6, 7, -2]
    a, b = ends(B, alph, n)
    mi = a if mi is None else min(mi, a); mt = b if mt is None else min(mt, b)
print("row 66 cells", len(cuts), " min initial", mi, " min terminal", mt, " 82K", 82 * K, " both > 82K:", mi > 82 * K and mt > 82 * K)
gen = [-6, -4, -3, -2, -1, 1, 2, 3, 4, 6, 7]
for n, b0, bn in [(67, 830 * K, 1000 * K), (110, 115 * K * K, 230 * K * K)]:
    B = [(t * S) // K for t in range(n + 1)]
    a, b = ends(B, [gen] * n, n)
    print(f"row {n}: initial {a} (> {b0}: {a > b0}), terminal {b} (> {bn}: {b > bn})")
print("ceil(5K/66)-1 =", -(-5 * K // 66) - 1)
