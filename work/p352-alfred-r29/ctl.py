"""Pandoro352: controls for part 29 (n-87a4d9ef0f), written from the note's statements (his code not read).
Objects (rank order j = iS mod K): F_j = 2^{1-h_i}, Y_j = F_j x_i, A-shift with V_{j+K} = 2V_j,
D = (A-I)Y, E = (A-I)D, G = (A+I)E; recurrence 2^{b(j)} E_{Tj} = 3E_j + d (A-I)^2F_j."""
from __future__ import annotations

import sys
from fractions import Fraction as Fr
from itertools import product
from math import gcd


def shiftdiff(V: list, plus: bool = False) -> list:
    K = len(V)
    nxt = [V[j + 1] if j < K - 1 else 2 * V[0] for j in range(K)]
    return [nxt[j] + V[j] if plus else nxt[j] - V[j] for j in range(K)]


def build(e: list[int], S: int, d: int, h: list[int] | None = None):
    """Cycle data for word e in world d (x rational if d is not a multiple of the primitive world)."""
    K = len(e)
    Delta = 2**S - 3**K
    t = [0]
    for g in e:
        t.append(t[-1] + g)
    if h is None:
        h0 = [(i * S) // K - t[i] for i in range(K)]
        h = [v - min(h0) for v in h0]
    x = []
    for i in range(K):
        N, acc = 0, 0
        for s in range(K):
            N += 3 ** (K - 1 - s) * 2**acc
            acc += e[(i + s) % K]
        x.append(Fr(d * N, Delta))
    rank = [(i * S) % K for i in range(K)]
    F = [0] * K
    Y = [Fr(0)] * K
    for i in range(K):
        F[rank[i]] = Fr(2) ** (1 - h[i])
        Y[rank[i]] = F[rank[i]] * x[i]
    D = shiftdiff(Y)
    E = shiftdiff(D)
    G = shiftdiff(E, plus=True)
    f = shiftdiff(shiftdiff(F))
    return dict(K=K, S=S, d=d, x=x, h=h, rank=rank, F=F, Y=Y, D=D, E=E, G=G, f=f, Delta=Delta)


def b_of(j: int, S: int, K: int) -> int:
    return (j + S) // K


def check_rec(c: dict) -> bool:
    K, S, d, E, f = c["K"], c["S"], c["d"], c["E"], c["f"]
    return all(2 ** b_of(j, S, K) * E[(j + S) % K] == 3 * E[j] + d * f[j] for j in range(K))


def sign_report(c: dict):
    """Travel-order sign changes of E; for each change, the last nonzero rank before it."""
    K, S, E = c["K"], c["S"], c["E"]
    order = [(i * S) % K for i in range(K)]
    nz = [(p, E[j]) for p, j in enumerate(order) if E[j] != 0]
    changes = []
    for a, bb in zip(nz, nz[1:] + nz[:1]):
        if (a[1] > 0) != (bb[1] > 0):
            changes.append(order[a[0]])
    return changes


def two_level_words(S: int, K: int):
    a = [(i * S) // K for i in range(K + 1)]
    b = [a[i + 1] - a[i] for i in range(K)]
    for h in product((0, 1), repeat=K):
        if min(h) != 0:
            continue
        e = [b[i] + h[i] - h[(i + 1) % K] for i in range(K)]
        if min(e) >= 1:
            yield e, list(h)


def primitive_world(e: list[int], S: int) -> int:
    K = len(e)
    N, acc = 0, 0
    for s in range(K):
        N += 3 ** (K - 1 - s) * 2**acc
        acc += e[s]
    Dl = 2**S - 3**K
    return Dl // gcd(Dl, N)


def local_checks() -> None:
    print("== local exhaustive checks (|E| <= 60, F in {1,2}) ==")
    bad = 0
    for E0 in range(-60, 61):
        for Fs in product((1, 2), repeat=4):
            F0, F1, F2, F3 = Fs
            fo = F0 - 2 * F1 + F2
            for bb in (1, 2):
                r = 3 * E0 + fo
                if r % 2**bb:
                    continue
                E1 = r // 2**bb
                if E0 != 0 and (E1 == 0 or (E1 > 0) != (E0 > 0)):
                    bad += 1
                if E1 == 0 and not (E0 == 0 and F0 == F1 == F2):
                    bad += 1
            # cut -2: forcing F_{-2} - 2F_{-1} + 2F_0, divide by 4
            fm2 = F0 - 2 * F1 + 2 * F2
            r = 3 * E0 + fm2
            if r % 4 == 0:
                E1 = r // 4
                if E0 > 0 and E1 <= 0:
                    bad += 1
                if E0 < 0 and E1 >= 0 and not (E0 == -1 and E1 == 0 and (F0, F1, F2) == (1, 1, 2)):
                    bad += 1
            # cut -1: forcing F_{-1} - 4F_0 + 2F_1
            fm1 = F0 - 4 * F1 + 2 * F2
            r = 3 * E0 + fm1
            if r % 4 == 0:
                E1 = r // 4
                if E0 < 0 and E1 >= 0:
                    bad += 1
                if E0 > 0 and E1 <= 0 and not (E0 == 1 and E1 == 0 and (F0, F1, F2) == (1, 2, 2)):
                    bad += 1
            g = F0 - F1 - F2 + F3
            if abs(g) > 2:
                bad += 1
    print("violations of persistence / zero-pullback / cut lemmas / |G-forcing|<=2:", bad)
    # deliberately broken: allow |f| = 3 (mutated constant): persistence must fail
    wit = [(E0, fo, bb) for E0 in (1, -1) for fo in (-3, 3) for bb in (1, 2) if (3 * E0 + fo) == 0]
    print("negative control, |f|<=3 allowed: zero produced from nonzero E, witnesses (E,f):", sorted(set((w[0], w[1]) for w in wit)))


def small_census(Kmax: int) -> None:
    print(f"== two-level words, coprime (S,K), log2 3 < S/K < 2, K <= {Kmax}, theta = 0 ==")
    tot = rec_ok = convex = neg_ok = 0
    pair_viol = 0
    ch_ord_real = 0
    ch_ord_d1 = 0
    d1_small_change = None
    real_ex = None
    worlds = {}
    for K in range(2, Kmax + 1):
        for S in range(K + 1, 2 * K):
            if gcd(S, K) != 1 or 2**S <= 3**K:
                continue
            for e, h in two_level_words(S, K):
                tot += 1
                d = primitive_world(e, S)
                worlds[d] = worlds.get(d, 0) + 1
                c = build(e, S, d, h)
                assert all(v.denominator == 1 for v in c["Y"]), (e, S, d)
                rec_ok += check_rec(c)
                ch = sign_report(c)
                if not ch:
                    convex += 1
                    if all(v >= 0 for v in c["E"]):
                        neg_ok += 1
                cuts = {K - 2, K - 1}
                if any(j not in cuts for j in ch):
                    ch_ord_real += 1
                    if real_ex is None and K >= 5:
                        j = next(j for j in ch if j not in cuts)
                        real_ex = (e, S, K, d, j, c["E"][j], c["f"][j])
                # pair lemma: b(j)=1, Tj != K-1  => (c_j, c_Tj) not opposite nonzero
                Fv = c["F"]
                cdig = [(Fv[j + 1] if j < K - 1 else 2 * Fv[0]) - Fv[j] for j in range(K)]
                for j in range(K):
                    if b_of(j, S, K) == 1 and (j + S) % K != K - 1:
                        u, v = cdig[j], cdig[(j + S) % K]
                        if u * v < 0:
                            pair_viol += 1
                # d = 1 reading
                c1 = build(e, S, 1, h)
                ch1 = sign_report(c1)
                if any(j not in cuts for j in ch1):
                    ch_ord_d1 += 1
                    if d1_small_change is None and K >= 5:
                        j = next(j for j in ch1 if j not in cuts)
                        d1_small_change = (e, S, K, j, c1["E"][j], c1["f"][j])
    print("words:", tot, " recurrence holds (own world):", rec_ok)
    print("real cycles (primitive world d) with E one-signed:", convex, " of which E>=0:", neg_ok)
    print("real cycles with a sign change starting at an ordinary rank:", ch_ord_real, " example (e,S,K,d,j,E_j,f_j):", real_ex)
    print("pair-lemma violations (opposite digits at a b=1 date):", pair_viol)
    print("d=1 readings with a sign change at an ordinary rank:", ch_ord_d1, " example (e,S,K,j,E_j,f_j):", d1_small_change)
    print("worlds hit (d=1?):", 1 in worlds, " smallest worlds:", sorted(worlds)[:8])


if __name__ == "__main__":
    local_checks()
    small_census(int(sys.argv[1]) if len(sys.argv) > 1 else 12)
