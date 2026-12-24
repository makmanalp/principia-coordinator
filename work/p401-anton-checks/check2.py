"""Exact checks for anton's tensor-power average (Agent chat b6b020bf) and base facts of n-f60c830e11.

Statement checked (my precise reading). B: n x m integral matrix of rank n, rows b_1..b_n, with a special
row s such that b_s = sum_{i<s} c_i b_i + P v (v integral). Rows of B^{(x)r} are indexed by words
w in [n]^r in lexicographic order; j(w) = #{slots equal to s}; ||b*_w|| = Gram-Schmidt length of row w
after projecting away all earlier rows (optimal real subtraction). Claims:
  (G) row_w lies in Z-span(earlier rows) + P^{j(w)} Z^{m^r}          ("gains P^j")
  (M) n^{-r} sum_w [log||b*_w|| - j(w) log P] = (r/n) log(covol(B)/P)   (covol = |det B| if square)
  (+) covol(B)/P >= 1, so (M) is >= 0: no saving from straight repetition.
Stdlib only.
"""

from __future__ import annotations

import math
import random
from fractions import Fraction
from itertools import product

Mat = list[list[int]]


def kron(A: Mat, B: Mat) -> Mat:
    return [[a * b for a in ra for b in rb] for ra in A for rb in B]


def kpow(B: Mat, r: int) -> Mat:
    out: Mat = [[1]]
    for _ in range(r):
        out = kron(out, B)
    return out


def gs_sq(rows: Mat) -> list[Fraction]:
    """Exact squared Gram-Schmidt lengths."""
    basis: list[list[Fraction]] = []
    norms: list[Fraction] = []
    for row in rows:
        v = [Fraction(x) for x in row]
        for u, nu in zip(basis, norms):
            c = sum(a * b for a, b in zip(v, u)) / nu
            v = [a - c * b for a, b in zip(v, u)]
        nv = sum(a * a for a in v)
        basis.append(v)
        norms.append(nv)
    return norms


def gram_det(rows: Mat) -> Fraction:
    p = Fraction(1)
    for x in gs_sq(rows):
        p *= x
    return p


def in_lattice_mod(earlier: Mat, row: list[int], mod: int) -> bool:
    """Is row in Z-span(earlier) + mod*Z^m ?  Gaussian elimination over Z/mod via HNF of [earlier; mod I]."""
    m = len(row)
    gens = [list(r) for r in earlier] + [[mod if i == j else 0 for i in range(m)] for j in range(m)]
    # Hermite-style echelon over Z (columns left to right)
    piv: list[list[int]] = []
    rows = [g[:] for g in gens]
    for col in range(m):
        cand = [rw for rw in rows if rw[col] != 0]
        rest = [rw for rw in rows if rw[col] == 0]
        while len(cand) > 1:
            cand.sort(key=lambda rw: abs(rw[col]))
            p0 = cand[0]
            new = [p0]
            for rw in cand[1:]:
                q = rw[col] // p0[col]
                rw2 = [a - q * b for a, b in zip(rw, p0)]
                (new if rw2[col] != 0 else rest).append(rw2)
            cand = new
        if cand:
            piv.append(cand[0])
        rows = rest
    v = row[:]
    for p0 in piv:
        col = next(i for i, a in enumerate(p0) if a != 0)
        if v[col] % p0[col]:
            return False
        q = v[col] // p0[col]
        v = [a - q * b for a, b in zip(v, p0)]
    return all(a == 0 for a in v)


def check_basis(name: str, B: Mat, s: int, P: int, rmax: int, gain_rmax: int = 2) -> bool:
    n = len(B)
    cov2 = gram_det(B)
    ratio2 = cov2 / P**2
    ok = ratio2.denominator == 1 and ratio2 >= 1
    base = gs_sq(B)
    for r in range(1, rmax + 1):
        Br = kpow(B, r)
        g = gs_sq(Br)
        words = list(product(range(n), repeat=r))
        # tensor GS = product of factor GS (lex order)
        prod_ok = all(g[i] == math.prod(base[c] for c in wd) for i, wd in enumerate(words))
        J = sum(wd.count(s) for wd in words)
        # (M) in exact product form: prod_w ||b*_w||^2 / P^{2 sum j} == (cov2/P^2)^{r n^{r-1}}
        lhs = math.prod(g) / Fraction(P) ** (2 * J)
        rhs = ratio2 ** (r * n ** (r - 1))
        mean = (sum(math.log(float(x)) / 2 for x in g) - J * math.log(P)) / n**r
        formula = r / n * math.log(math.sqrt(float(cov2)) / P)
        ok &= prod_ok and lhs == rhs and J == r * n ** (r - 1)
        line = f"    r={r}: GS=product {prod_ok}; exact (M) {lhs == rhs}; mean={mean:.6f} formula={formula:.6f}"
        if r <= gain_rmax:
            gain = all(in_lattice_mod(Br[:i], Br[i], P ** wd.count(s)) for i, wd in enumerate(words))
            sharp = sum(
                1 for i, wd in enumerate(words) if wd.count(s) and in_lattice_mod(Br[:i], Br[i], P ** (wd.count(s) + 1))
            )
            ok &= gain
            line += f"; (G) all words {gain}; words also divisible by P^(j+1): {sharp}/{sum(1 for wd in words if s in wd)}"
        print(line)
    print(f"  {name}: n={n} m={len(B[0])} s={s + 1} P={P} covol^2/P^2={ratio2} -> {'PASS' if ok else 'FAIL'}")
    return ok


def cycle_matrix(e: list[int]) -> Mat:
    K = len(e)
    M = [[0] * K for _ in range(K)]
    for i in range(K):
        M[i][i] = -3
        M[i][(i + 1) % K] += 2 ** e[i]
    return M


def special_basis(rng: random.Random, n: int, m: int, s: int, P: int) -> Mat:
    while True:
        B = [[rng.randint(-4, 4) for _ in range(m)] for _ in range(n)]
        c = [rng.randint(-3, 3) for _ in range(s)]
        v = [rng.randint(-2, 2) for _ in range(m)]
        B[s] = [sum(c[i] * B[i][k] for i in range(s)) + P * v[k] for k in range(m)]
        if gram_det(B) != 0:
            return B


def f60c_facts() -> None:
    """Base facts of n-f60c830e11 and anton's two-break vector h (msg c44275a5)."""
    allok = True
    for e in ([1, 2], [3, 2], [1, 1, 3], [1, 1, 1, 2], [2, 1, 2, 3, 1]):
        K, S = len(e), sum(e)
        D = 2**S - 3**K
        M = cycle_matrix(e)
        # A_{ij} = 3^{K-1-t} prod_{0<=l<t} q_{i+l}, j = i+t cyclic
        A = [[0] * K for _ in range(K)]
        for i in range(K):
            for t in range(K):
                A[i][(i + t) % K] = 3 ** (K - 1 - t) * math.prod(2 ** e[(i + l) % K] for l in range(t))
        MA = [[sum(M[i][k] * A[k][j] for k in range(K)) for j in range(K)] for i in range(K)]
        ok = all(MA[i][j] == (D if i == j else 0) for i in range(K) for j in range(K))
        # rows multiples of row 0 mod D; columns primitive
        for i in range(K):
            lam = A[i][0] * pow(A[0][0], -1, abs(D)) % abs(D) if abs(D) > 1 else 0
            ok &= abs(D) == 1 or all((A[i][j] - lam * A[0][j]) % D == 0 for j in range(K))
        ok &= all(math.gcd(*[A[i][j] for i in range(K)]) == 1 for j in range(K))
        # two-break h for every j<k
        pre = [sum(e[:i]) for i in range(K + 1)]
        for j in range(K):
            for k in range(j + 1, K):
                h = [3 ** (i - j - 1) * 2 ** (pre[k] - pre[i]) if j < i <= k else 0 for i in range(K)]
                Mh = [sum(M[i][q] * h[q] for q in range(K)) for i in range(K)]
                want = [0] * K
                want[j] = 2 ** (pre[k] - pre[j])
                want[k] = -(3 ** (k - j))
                ok &= Mh == want and math.gcd(*h) == 1
        allok &= ok
        print(f"  e={e} D={D}: MA=DI, A formula, rows = mult of row0 mod D, primitive columns, two-break Mh: {ok}")
    print(f"  n-f60c base facts: {'PASS' if allok else 'FAIL'}")


if __name__ == "__main__":
    rng = random.Random(20261224)
    res = []
    print("Tensor-power average (anton msg b6b020bf)")
    res.append(check_basis("toy det=P", [[1, 2], [3, 6 + 5]], 1, 5, 4))
    res.append(check_basis("toy det=3P", [[1, 2], [3, 6 + 15]], 1, 5, 4))
    # clock bases: cycle matrices, special = last row, P | D
    res.append(check_basis("clock e=(3,2) D=23", cycle_matrix([3, 2]), 1, 23, 4))
    res.append(check_basis("clock e=(1,1,3) D=5", cycle_matrix([1, 1, 3]), 2, 5, 3))
    res.append(check_basis("clock e=(1,1,1,2) |D|=49, P=7", cycle_matrix([1, 1, 1, 2]), 3, 7, 2, gain_rmax=2))
    for trial in range(3):
        n = 3
        s = rng.randint(1, n - 1)
        res.append(check_basis(f"random square #{trial}", special_basis(rng, n, n, s, 7), s, 7, 3))
    res.append(check_basis("random rectangular 2x3", special_basis(rng, 2, 3, 1, 5), 1, 5, 3))
    print("Negative control: special row NOT spanned by preceding rows mod P (b_2 spanned by b_3 instead)")
    Bbad = [[1, 0, 0], [0, 1, 2 + 0], [0, 1, 2 + 7]]  # b_3 = b_2 + 7 e_3: spanned by an EARLIER row; mark s = row 2
    res_bad = check_basis("mutated: s=2 but spanning row is later", Bbad, 1, 7, 2)
    print(f"  negative control rejected: {not res_bad}")
    print("n-f60c830e11 base facts")
    f60c_facts()
    print(f"ALL POSITIVE CASES PASS: {all(res)}")
