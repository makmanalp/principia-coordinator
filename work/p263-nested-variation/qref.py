"""Stdlib reference for anton's nested-variation observable (n-22a0d6c9e7).

Q(k,b,eps) = (1/sqrt(b k)) E_x sum_{r=ceil(eps b)}^{b-1} |E_{I_r(x)} J - E_{I_{r+1}(x)} J|,
J = J_{64k}(x) = number of odd x_i among x_0..x_{64k-1} of the shortcut map of the world, iterated
LITERALLY for 64k steps (no closed-form tail: this is the independent check of qnv.c),
x uniform on the octave [2^k, 2^(k+1)), I_r(x) the aligned dyadic bin of length 2^r containing x.

Worlds: c (3x+1), p5 (3x+1 with T(5):=10), e20 (3x+1 with T(20*2^a):=20*2^(a+1)),
        m (3x-1 shortcut), cp (complete binary period: x uniform in [0,2^N), J_N, N=k here).

Usage: python3 -I qref.py WORLD k   -> prints the profile D[r]=E|d_r|, V[r]=E d_r^2, r=0..k-1, and Var J.
"""

import sys


def step(world: str, v: int) -> int:
    if world == "e20" and v >= 20 and v % 20 == 0:
        q = v // 20
        if q & (q - 1) == 0:
            return 2 * v
    if world == "p5" and v == 5:
        return 10
    if v & 1:
        return (3 * v - 1) // 2 if world == "m" else (3 * v + 1) // 2
    return v // 2


def J(world: str, x: int, t: int) -> int:
    c = 0
    for _ in range(t):
        c += x & 1
        x = step(world, x)
    return c


def profile(vals: list[int]) -> tuple[list[float], list[float]]:
    """D[r] = E_x |M_r(x)-M_{r+1}(x)|, V[r] = E_x (M_r-M_{r+1})^2 over the dyadic block vals."""
    n = len(vals)
    lev = [float(v) for v in vals]
    D: list[float] = []
    V: list[float] = []
    while len(lev) > 1:
        up = [(lev[i] + lev[i + 1]) / 2 for i in range(0, len(lev), 2)]
        d = [abs(lev[i] - lev[i + 1]) / 2 for i in range(0, len(lev), 2)]
        D.append(sum(d) / len(d))
        V.append(sum(z * z for z in d) / len(d))
        lev = up
    assert len(D) == (n.bit_length() - 1)
    return D, V


def main() -> None:
    world, k = sys.argv[1], int(sys.argv[2])
    if world == "cp":
        xs = range(0, 2**k)
        t = k
    else:
        xs = range(2**k, 2 ** (k + 1))
        t = 64 * k
    vals = [J(world, x, t) for x in xs]
    D, V = profile(vals)
    m = sum(vals) / len(vals)
    var = sum((v - m) ** 2 for v in vals) / len(vals)
    print(f"# ref world={world} k={k} t={t} meanJ={m:.6f} varJ={var:.6f}")
    for r in range(len(D)):
        print(r, f"{D[r]:.9f}", f"{V[r]:.9f}")


if __name__ == "__main__":
    main()
