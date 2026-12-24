"""Switch-density entropy count (Proposition D of the note) and its controls.
Stdlib, exact integers.  usage: python3 -I density.py

Finite inequality tested:  for a two-level word with rank letters F_j in {1,2},
T = #{0<=u<=K-2 : F_u != F_{u+1}}, n letters, J = retained ranks,
   log2(|J|/((2L+1)(n+1))) <= n*(h2(t)+t),  t = T/|J| <= 2/3,
whenever every D value is taken at most 2L+1 times and D_j < 3^n.
"""
from __future__ import annotations

import math
import random
from collections import Counter
from math import gcd

LOG23 = math.log2(3)


def h2(t: float) -> float:
    return 0.0 if t <= 0 or t >= 1 else -t * math.log2(t) - (1 - t) * math.log2(1 - t)


def g(t: float) -> float:
    return h2(t) + t


def tau0(c: float) -> float:
    """largest t <= 2/3 with g(t) < c"""
    lo, hi = 0.0, 2 / 3
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if g(mid) < c else (lo, mid)
    return lo


def world_cycle(S: int, K: int, F: list[int]) -> tuple[list[int], int, list[int]]:
    """The 3x+c cycle (c = 2^S - 3^K, then reduced) of the two-level word with
    rank letters F; returns (Y in rank order, c, x in travel order)."""
    h = [1 - (F[i * S % K] - 1) for i in range(K)]  # F = 2^(1-h)
    t = [i * S // K - h[i] for i in range(K)] + [S - h[0]]
    e = [t[i + 1] - t[i] for i in range(K)]
    assert min(e) >= 1, "word not admissible"
    c = 2**S - 3**K
    E = 0  # x0 = sum 3^(K-1-i) 2^(E_i)
    x0 = 0
    p3 = [1]
    for _ in range(K - 1):
        p3.append(p3[-1] * 3)
    for i in range(K):
        x0 += p3[K - 1 - i] << E
        E += e[i]
    xs = [x0]
    for i in range(K - 1):
        q, r = divmod(3 * xs[-1] + c, 1 << e[i])
        assert r == 0
        xs.append(q)
    assert 3 * xs[-1] + c == xs[0] << e[-1]
    gg = gcd(c, *xs)
    xs = [v // gg for v in xs]
    c //= gg
    Y = [0] * K
    for i in range(K):
        Y[i * S % K] = F[i * S % K] * xs[i]
    return Y, c, xs


def windows(S: int, K: int, F: list[int], n: int) -> tuple[list[int], dict[int, tuple[int, ...]]]:
    """retained ranks J and the n-letter history of X_1 along u -> u - S"""
    out = {}
    for j in range(K):
        u = j
        w = []
        ok = True
        for _ in range(n):
            u = (u - S) % K
            if u == K - 1:
                ok = False
                break
            w.append(F[u + 1] - F[u])
        if ok and j != K - 1:
            out[j] = tuple(w)
    return sorted(out), out


def ent(c: Counter) -> float:
    tot = sum(c.values())
    return -sum(v / tot * math.log2(v / tot) for v in c.values())


def main() -> None:
    print("thresholds: (1+a)*g(tau) < log2 3")
    for a in (0.1049, 0.173, 0.375, 0.5, 0.75, 1.0, 1.01, 3.117, 12.3):
        print(f"  a={a:<7} tau0={tau0(LOG23 / (1 + a)):.5f}")
    rng = random.Random(189)
    # 1. the letter-entropy bound and the Markov count on admissible words
    print("\nrealized window entropy vs n*g(T/|J|) (must hold for every word)")
    for S, K in ((485, 306), (24727, 15601)):
        d = S - K  # F = 1 only on ranks < S-K is always admissible
        for dens in (0.01, 0.05, 0.2, 0.5):
            for n in (6, 12):
                F = [1 if (j < d and rng.random() < dens) else 2 for j in range(K)]
                # admissibility: clock-1 transitions u -> u+S-K (u < 2K-S) need F' >= F
                assert all(F[u + S - K] >= F[u] for u in range(2 * K - S))
                T = sum(F[u] != F[u + 1] for u in range(K - 1))
                J, win = windows(S, K, F, n)
                H = ent(Counter(win.values()))
                t = T / len(J)
                tot_nz = sum(sum(1 for z in w if z) for w in win.values())
                assert tot_nz <= n * T
                assert H <= n * g(min(t, 2 / 3)) + 1e-9, (S, K, dens, n)
                rho = 2 * t
                heavy = sum(1 for w in win.values() if sum(1 for z in w if z) >= rho * n)
                assert heavy * rho * n <= n * T + 1e-9
                print(f"  (S,K)=({S},{K}) dens={dens} n={n}: T={T} t={t:.4f} H(window)={H:.3f} <= {n * g(min(t, 2 / 3)):.3f}; distinct windows {len(set(win.values()))}")
    # 2. world control (CONTROLS rows 1 and 3): a sparse word is a real cycle of 3x+c
    print("\nworld control: sparse two-level words as 3x+c cycles")
    for S, K, runs in ((485, 306, 1), (24727, 15601, 1), (24727, 15601, 300)):
        d = S - K
        F = [2] * K
        cuts = sorted(rng.sample(range(1, d), 2 * runs))
        for i in range(runs):
            for j in range(cuts[2 * i], cuts[2 * i + 1]):
                F[j] = 1
        T = sum(F[u] != F[u + 1] for u in range(K - 1))
        Y, c, xs = world_cycle(S, K, F)
        Lam = S * math.log(2) - K * math.log(3)
        assert all(v % 2 == 1 for v in xs) and len(set(xs)) == K
        # the c = 1 scales (what a 3x+1 cycle would satisfy)
        Z = K / (3 * Lam)
        L = math.ceil(math.log(4 * Z, 3))
        D0cap = 2 / (3 * Lam)
        n = math.ceil(math.log(2 * D0cap, 3)) + 1
        J = K - n - 1
        lhs = math.log2(J / ((2 * L + 1) * (n + 1)))
        rhs = n * g(T / J)
        # transfer of the identities: 2^b Y' = 3Y + cF, hence 2^b D' = 3D + c X_1
        Yx = Y + [2 * Y[0]]
        D = [Yx[j + 1] - Yx[j] for j in range(K)]
        rec = all(
            (D[(u + S) % K] << ((u + S) // K)) == 3 * D[u] + c * (F[u + 1] - F[u])
            for u in range(K - 1)
            if (u + S) % K != K - 1 and (u + 1 + S) // K == (u + S) // K
        )
        conv = all(D[j + 1] >= D[j] for j in range(K - 1))
        mult = max(Counter(D).values())
        print(
            f"  (S,K)=({S},{K}) T={T}: world c has {c.bit_length()} bits, c==1: {c == 1}; D-recurrence (with c) holds: {rec}; "
            f"D monotone: {conv}; max multiplicity of a D value: {mult}; true max D has {max(D).bit_length()} bits vs c=1 cap 3^n, n={n} ({math.ceil(n * LOG23)} bits)"
        )
        print(f"     c=1 inequality  {lhs:.3f} <= {rhs:.3f} : {'holds' if lhs <= rhs else 'VIOLATED -> a 3x+1 cycle of this shape is excluded; the 3x+c cycle exists'}")


if __name__ == "__main__":
    main()
