"""Section 4 of n-a50467f83f: (a) the direction-count lemma for binary forms, (b) the
short-interval collinearity lemma, each with a broken-input control. Written from the note's
statements, not from any author code (none seen)."""
from __future__ import annotations

import random
from fractions import Fraction
from itertools import product


def v3(n: int) -> int:
    if n == 0:
        return 10**9
    k = 0
    n = abs(n)
    while n % 3 == 0:
        n //= 3
        k += 1
    return k


def p1_reps(M: int) -> list[tuple[int, int]]:
    """Primitive representatives of P^1(Z/M), M a power of 3."""
    return [(1, y) for y in range(M)] + [(3 * z, 1) for z in range(M // 3)]


def cls(u: tuple[int, int], M: int) -> tuple[int, int]:
    a, b = u[0] % M, u[1] % M
    if a % 3:
        return (1, b * pow(a, -1, M) % M)
    return (a * pow(b, -1, M) % M, 1)


def count_classes(k: int, root_mod: int, class_mod: int, forms=None) -> dict[int, int]:
    """For primitive degree-k binary forms mod root_mod: number of classes mod class_mod
    among primitive roots mod root_mod. Exhaustive when forms is None."""
    reps = p1_reps(root_mod)
    mon = [[pow(u[0], k - i, root_mod) * pow(u[1], i, root_mod) % root_mod for i in range(k + 1)] for u in reps]
    rc = [cls(u, class_mod) for u in reps]
    hist: dict[int, int] = {}
    it = forms if forms is not None else product(range(root_mod), repeat=k + 1)
    for f in it:
        if all(c % 3 == 0 for c in f):
            continue
        s = set()
        for mv, c in zip(mon, rc):
            if sum(a * b for a, b in zip(f, mv)) % root_mod == 0:
                s.add(c)
        hist[len(s)] = hist.get(len(s), 0) + 1
    return dict(sorted(hist.items()))


def planted_forms(k: int, M: int, n: int, rng) -> list[tuple[int, ...]]:
    """Forms that are products of k random linear forms plus small 3-adic noise: many roots."""
    out = []
    for _ in range(n):
        poly = [1]
        for _ in range(k):
            a, b = rng.randrange(M), rng.randrange(M)
            # multiply by (b X - a Y): coefficients in X^{k-i} Y^i order
            new = [0] * (len(poly) + 1)
            for i, c in enumerate(poly):
                new[i] += c * b
                new[i + 1] -= c * a
            poly = new
        noise = 3 ** rng.randint(1, 6)
        out.append(tuple((c + noise * rng.randrange(M)) % M for c in poly))
    return out


def collinearity(nstrings: int, steps: int, seed: int):
    """Random strings, b,c in {1,2,3}, corrections in {-1,0,1}. For marked t<u<w with
    tau(w)-tau(t) = W, record min pairwise class agreement v3(det) of the u's over
    noncollinear triples. The lemma (width Q/3) needs agreement < 3W; width Q would need < W."""
    rng = random.Random(seed)
    worst = {}  # W -> max agreement among noncollinear triples
    ntrip = 0
    for _ in range(nstrings):
        b = [rng.randint(1, 3) for _ in range(steps)]
        c = [rng.randint(1, 3) for _ in range(steps)]
        a = [rng.randint(-1, 1) for _ in range(steps)]
        f = [rng.randint(-1, 1) for _ in range(steps)]
        tau = [0]
        Bx = [0]; By = [0]
        cx = [0]; cy = [0]
        for i in range(steps):
            tau.append(tau[-1] + 2 + b[i] + c[i])
            cx.append(3 * cx[-1] + 2 ** Bx[-1] * a[i])
            cy.append(3 * cy[-1] + 2 ** By[-1] * f[i])
            Bx.append(Bx[-1] + b[i]); By.append(By[-1] + c[i])
        marked = [t for t in range(1, steps + 1) if a[t - 1] or f[t - 1]]
        U = {t: (-cx[t], -cy[t]) for t in marked}
        Z = {t: (Fraction(U[t][0], 3**t), Fraction(U[t][1], 3**t)) for t in marked}
        for i, t in enumerate(marked):
            assert U[t][0] % 3 or U[t][1] % 3
            assert abs(U[t][0]) <= 2 ** tau[t] and abs(U[t][1]) <= 2 ** tau[t]
            for j in range(i + 1, len(marked)):
                uu = marked[j]
                # chord identity: 3^u (z_u - z_t) = -diag(2^Bx_t, 2^By_t) * correction(t,u)
                Cx = 2 ** (Bx[uu] - Bx[t]) * 0  # placeholder to keep names short
                corr_x = sum(3 ** (uu - 1 - k) * 2 ** (Bx[k] - Bx[t]) * a[k] for k in range(t, uu))
                corr_y = sum(3 ** (uu - 1 - k) * 2 ** (By[k] - By[t]) * f[k] for k in range(t, uu))
                ch = (U[uu][0] - 3 ** (uu - t) * U[t][0], U[uu][1] - 3 ** (uu - t) * U[t][1])
                assert ch == (-(2 ** Bx[t]) * corr_x, -(2 ** By[t]) * corr_y)
                assert abs(corr_x) <= 2 ** (tau[uu] - tau[t]) and abs(corr_y) <= 2 ** (tau[uu] - tau[t])
                for w in marked[j + 1:]:
                    d1 = (Z[uu][0] - Z[t][0], Z[uu][1] - Z[t][1])
                    d2 = (Z[w][0] - Z[t][0], Z[w][1] - Z[t][1])
                    if d1[0] * d2[1] - d1[1] * d2[0] == 0:
                        continue
                    ntrip += 1
                    agree = min(v3(U[t][0] * U[uu][1] - U[t][1] * U[uu][0]),
                                v3(U[t][0] * U[w][1] - U[t][1] * U[w][0]))
                    W = tau[w] - tau[t]
                    worst[W] = max(worst.get(W, 0), agree)
    return ntrip, worst


if __name__ == "__main__":
    print("(a) section 7 replication, quadratics: roots mod 81, classes mod 9:", count_classes(2, 81, 9))
    print("    cubics: roots mod 27, classes mod 3:", count_classes(3, 27, 3))
    rng = random.Random(7)
    print("    planted k=2, roots mod 3^6, classes mod 3^3 (Q=3):", count_classes(2, 729, 27, planted_forms(2, 729, 3000, rng)))
    print("    planted k=3, roots mod 3^6, classes mod 3^2 (Q=2):", count_classes(3, 729, 9, planted_forms(3, 729, 1500, rng)))
    print("    planted k=4, roots mod 3^4, classes mod 3 (Q=1):", count_classes(4, 81, 3, planted_forms(4, 81, 4000, rng)))
    print("    BROKEN modulus 3^{k(Q-1)}: k=2,Q=2, roots mod 9, classes mod 9:", count_classes(2, 9, 9))
    print("    BROKEN k=3,Q=2, roots mod 3^3 (< 3^{k(Q-1)+1}=81), classes mod 9:", count_classes(3, 27, 9))
    ntrip, worst = collinearity(4000, 7, 11)
    print("(b) collinearity: noncollinear triples", ntrip)
    print("    W: max class agreement v3 | lemma bound 3W | broken width-Q bound W")
    for W in sorted(worst):
        print(f"    {W:3d}: {worst[W]:3d}   ok={worst[W] < 3 * W}   broken_ok={worst[W] < W}")
