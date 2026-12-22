"""Construction 5 (crossings.md): first crossings, readouts (1) and injectivity (2), on divergence-side controls.

Pandoro265, 21 Dec 2026.  Written from the note's statement.  World map F (possibly planted); multiplier q.
Readouts claimed in (1) (with q in place of 3 for the 5x+1 transfer):
  x = - sum_j q^(-j) 2^(t_j)   (mod 2^h),  t_j = time of the j-th odd state among the next h steps;
  x =   sum_j q^(j-1) 2^(-p_j) (mod q^k),  p_j = distance back to the j-th most recent odd state.
We check (1) at every selected crossing x_i, and the injectivity H(U,V|Y) = 0 exhaustively over Z when M > P.
Controls: ray5 T(5*2^a) := 5*2^(a+1); ray20 T(20*2^a) := 20*2^(a+1); swap (planted all-odd orbit from 7,
(3y+1)/2 if y = 3 mod 4 else (3y-1)/2); genuine 3x+1 rising stretch from 27; 5x+1 orbit of 7 (q = 5).
"""

from __future__ import annotations

import os
import sys
from itertools import product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


def on_ray(n: int, m: int) -> bool:
    if n % m:
        return False
    r = n // m
    return r & (r - 1) == 0


def make_map(world: str):
    def T(n: int) -> int:
        return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

    if world == "ray5":
        return lambda n: 2 * n if on_ray(n, 5) else T(n)
    if world == "ray20":
        return lambda n: 2 * n if on_ray(n, 20) else T(n)
    if world == "swap":
        return lambda n: (3 * n + 1) // 2 if n % 4 == 3 else ((3 * n - 1) // 2 if n % 2 else n // 2)
    if world == "5x+1":
        return lambda n: n // 2 if n % 2 == 0 else (5 * n + 1) // 2
    return T


def run(world: str, start: int, pre: int, ncross: int, Dc: int, h: int, k: int, q: int) -> str:
    F = make_map(world)
    orb = [start]
    while len(orb) < 4000 and orb[-1] < 10**200:
        orb.append(F(orb[-1]))
    i0 = pre
    while orb[i0] % 3 == 0:
        i0 += 1
    idx = [i0]
    while len(idx) < ncross:
        target = Dc * orb[idx[-1]]
        j = idx[-1] + 1
        while j < len(orb) and orb[j] < target:
            j += 1
        if j >= len(orb):
            break
        idx.append(j)
    xs = [orb[i] for i in idx]
    bad_u = bad_v = 0
    wit = None
    Mod2, Mod3 = 2**h, q**k
    qi2 = pow(q, -1, Mod2)
    i2 = pow(2, -1, Mod3)
    Yrows = []
    for i in idx:
        fut = [t for t in range(h) if orb[i + t] % 2] if i + h < len(orb) else None
        past = [i - s for s in range(i - 1, -1, -1) if orb[s] % 2][:k]  # distances p_j (positive)
        if fut is None or len(past) < k:
            return f"  {world}: orbit too short for h={h}, k={k}"
        upred = (-sum(pow(qi2, j + 1, Mod2) * 2**t for j, t in enumerate(fut))) % Mod2
        vpred = sum(q**j * pow(i2, p, Mod3) for j, p in enumerate(past)) % Mod3
        x = orb[i]
        if upred != x % Mod2:
            bad_u += 1
            wit = wit or (x, "mod 2^h", upred, x % Mod2)
        if vpred != x % Mod3:
            bad_v += 1
            wit = wit or (x, "mod q^k", vpred, x % Mod3)
        Yrows.append((tuple((j, t) for j, t in enumerate(fut)), tuple((j, p) for j, p in enumerate(past))))
    n = len(xs)
    P = sum((Dc - 1) * x for x in xs)
    inj = "n.a."
    if n <= 12:
        seen_w, seen_y = set(), {}
        func = True
        for Z in product(range(Dc), repeat=n):
            W = sum(z * x for z, x in zip(Z, xs))
            seen_w.add(W)
            Y: dict = {}
            for z, (fr, pr) in zip(Z, Yrows):
                for key in fr:
                    Y[("+",) + key] = Y.get(("+",) + key, 0) + z
                for key in pr:
                    Y[("-",) + key] = Y.get(("-",) + key, 0) + z
            ky = tuple(sorted(Y.items()))
            uv = (W % Mod2, W % Mod3)
            if seen_y.setdefault(ky, uv) != uv:
                func = False
        inj = f"W distinct {len(seen_w) == Dc**n}, (U,V) a function of Y {func}, M > P {Mod2 * Mod3 > P}"
    return (f"  {world:6s} crossings n={n} x={xs[:5]}{'...' if n > 5 else ''}: readout (1) fails at {bad_u} (mod 2^{h}) + {bad_v} (mod {q}^{k})"
            f" of {n} crossings; first witness {wit}; injectivity: {inj}")


def main() -> None:
    out = ["== Construction 5: readouts (1) and injectivity (2) on escape controls (D_i = 2)"]
    out.append(run("3x+1", 27, 8, 6, 2, 12, 3, 3))
    out.append(run("ray5", 17, 3, 10, 2, 16, 2, 3))
    out.append(run("ray20", 17, 3, 10, 2, 16, 2, 3))
    out.append(run("swap", 7, 4, 10, 2, 16, 3, 3))
    out.append(run("5x+1", 7, 12, 10, 2, 16, 8, 5))
    out.append("  (ray5/ray20 start at 17: 17 -> 26 -> 13 -> 20 -> ray; past readout uses the odd states 13, 17)")
    print("\n".join(out))


if __name__ == "__main__":
    main()
