"""Section 3 of n-cfa6c0b7c2: exact local sizes at N = 15601 and a model check of the pivot order.

Stdlib, exact arithmetic.  Dingus200, 2026-12-24.  Imports schedule/CD/least_T from drop.py (same folder, mine).
(a) local data of Z = (Q-1)U - W = Q h L T at 2 and 3, and the per-row log-product under both pivot orders;
(b) model of the form matrix at a finite place: rows g in the interior box, -1 at g, +1 at gQ, arbitrary
    rational entries at columns of strictly lower real weight.  det must be (-1)^|I| (pivot g) / +1 (pivot gQ).
    Broken controls: Q of finite order (chains close up), and a non-strict tie in the 'lower' terms.
"""
import itertools
import random
import sys
from fractions import Fraction
from math import log2

sys.path.insert(0, sys.argv[1])
from drop import CD, least_T, schedule  # noqa: E402

sys.set_int_max_str_digits(0)


def v(n: int, p: int) -> int:
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def part_a() -> None:
    d, N = 2, 15601
    B = 4
    A, S, r = schedule(d, N)
    C, D = CD(A, S, N)
    L = 2**64 * 3**32
    T = least_T(C, D, S, L)
    H = L * T
    x0 = (C + (H << S)) // D
    for eta in (Fraction(1, 20), Fraction(1, 100)):
        tmax = int(eta * N)
        t = min(range(1, tmax + 1), key=lambda u: min(u * r % N, N - u * r % N))
        k = t * r % N
        big = k > N - k
        E = (1 << A[t]) * (B if big else 1)
        h = 3**t - E
        Ct = 0
        for j in range(t):
            Ct = 3 * Ct + (1 << A[j])
        U = h * x0 + Ct
        Aext = A + [a + S for a in A]
        terms = [(j, (1 << Aext[j + t]) - E * (1 << A[j])) for j in range(N)]
        nz = [(j, w) for j, w in terms if w]
        W3N = sum(3 ** (N - 1 - j) * w for j, w in nz)  # 3^N W
        assert W3N == h * C + D * Ct
        Z3N = D * U - W3N  # 3^N Z
        assert Z3N == (h * H) << S
        assert all(abs(w) == (B - 1) << (A[j] + A[t]) for j, w in nz)
        v2Z, v3Z = v(Z3N, 2), v(Z3N, 3) - N
        lU, lx, lL = log2(abs(U)), log2(x0), log2(L)
        print(f"eta={eta}: t={t} rank tr mod N={k} E={'B*' if big else ''}2^A_t  nonzero W-summands={len(nz)}"
              f" (bound 1/eta={1/eta})  log2|h|={log2(abs(h)):.1f} (eta*S={float(eta)*S:.0f})")
        print(f"   log2|U|={lU:.1f} log2 x0={lx:.1f} log2 H={log2(H):.1f}  v2(U)={v(U,2)} v3(U)={v(U,3)}"
              f"  v2(Z)={v2Z} (= S+64: {v2Z == S + 64})  v3(Z)={v3Z} (= -N+32: {v3Z == -N + 32})")
        own = lU - (S + 64) - 32 * log2(3)
        swp = lU - 64 + (N - 32) * log2(3)
        print(f"   per-row log2 product, note's order (2: pivot gU, 3: pivot gQU): {own:.1f}"
              f"   swapped order: {swp:.1f}   difference {swp - own:.1f} (S + N log2 3 = {S + N*log2(3):.1f})")


def det(M: list[list[Fraction]]) -> Fraction:
    n, M, dt = len(M), [row[:] for row in M], Fraction(1)
    for c in range(n):
        p = next((i for i in range(c, n) if M[i][c]), None)
        if p is None:
            return Fraction(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            dt = -dt
        dt *= M[c][c]
        for i in range(c + 1, n):
            if M[i][c]:
                f = M[i][c] / M[c][c]
                for j in range(c, n):
                    M[i][j] -= f * M[c][j]
    return dt


def model(R: int, margin: int, Q: tuple[int, ...], wts: tuple[int, ...], pivot: str, rng: random.Random,
          cyc: int = 0, tie: bool = False) -> Fraction:
    """Box [-R,R]^s, interior shrunk by margin; real weight of g = <wts, g> (Q must have weight 0).
    Columns = replaced coordinates; unreplaced coordinates are eliminated by their unit rows.
    cyc > 0: first coordinate taken mod cyc (Q of finite order).  tie: allow 'lower' entries at equal weight."""
    s = len(Q)
    assert sum(a * b for a, b in zip(Q, wts)) == 0
    rngs = [range(cyc) if (cyc and i == 0) else range(-R + margin, R - margin + 1) for i in range(s)]
    inner = list(itertools.product(*rngs))

    def mul(g: tuple[int, ...], k: int = 1) -> tuple[int, ...]:
        o = tuple(a + k * b for a, b in zip(g, Q))
        return ((o[0] % cyc,) + o[1:]) if cyc else o

    cols = inner if pivot == "g" else [mul(g) for g in inner]
    idx = {c: i for i, c in enumerate(cols)}
    wt = lambda g: sum(a * b for a, b in zip(g[1:] if cyc else g, wts[1:] if cyc else wts))  # noqa: E731
    M = [[Fraction(0)] * len(cols) for _ in inner]
    for i, g in enumerate(inner):
        for c, j in idx.items():
            if wt(c) < wt(g) or (tie and wt(c) == wt(g)):
                if rng.random() < 0.5:
                    M[i][j] = Fraction(rng.randint(-9, 9), rng.randint(1, 9))
        if g in idx:
            M[i][idx[g]] = Fraction(-1)
        if mul(g) in idx:
            M[i][idx[mul(g)]] = Fraction(1)
    return det(M), len(inner)


def part_b() -> None:
    rng = random.Random(200)
    ok = 0
    cases = [((1, 0), (0, 1)), ((1, 0), (0, 0)), ((2, -3), (3, 2)), ((1, 1), (1, -1)), ((0, 2), (1, 0))]
    for Q, w in cases:
        for pivot in ("g", "gQ"):
            for _ in range(20):
                dt, n = model(4, 1, Q, w, pivot, rng)
                want = Fraction((-1) ** n if pivot == "g" else 1)
                assert dt == want, (Q, w, pivot, dt)
                ok += 1
    Q3, w3 = (1, 0, 0), (0, 1, -2)
    for pivot in ("g", "gQ"):
        for _ in range(5):
            dt, n = model(2, 0, Q3, w3, pivot, rng)
            assert dt == ((-1) ** n if pivot == "g" else 1)
            ok += 1
    print(f"(b) model form matrices: {ok} random instances, det = (-1)^|I| (pivot gU) or +1 (pivot gQU): all ok")
    dt, n = model(3, 0, (1, 0), (0, 1), "g", rng, cyc=5)
    print(f"    broken control 1, Q of order 5 (chains close into cycles): det = {dt}  (n={n})  -> rejected: {dt == 0}")
    z = sum(model(3, 1, (1, 0), (0, 1), "g", rng, tie=True)[0] != (-1) ** 25 for _ in range(20))
    print(f"    broken control 2, non-strict ties in the lower terms: det differs from (-1)^|I| in {z}/20 samples")
    # explicit singular witness for a tie: row g = -e_g + e_gQ, and row gQ given the tied entry +e_g - ... 
    M = [[Fraction(-1), Fraction(1)], [Fraction(1), Fraction(-1)]]
    print("    tie witness: rows (-1, 1) and (1, -1) [second row has a tied 'lower' entry +1 at g, top end gQ^2 outside]: det =", det(M))


if __name__ == "__main__":
    part_a()
    part_b()
