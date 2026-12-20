"""Twisted labels on integers and their Hankel windows (anton's window: X <= i < 2X, 0 <= j < X//32).

World d, prime p >= 5.  A twisted label is f : N -> F_p with f(n) = 2 * 3^(-v(n)) * f(T_d(n)).
It is nonzero only on basins of cycles with p | 2^k - 3^m (and on divergent classes, none known).
We build f from one resonant cycle (value 1 at its least element), check the two defining identities
f(2n) = 2 f(n), 3 f(2n+1) = 2 f(3n+(d+3)/2) on [1, 3X], and print the F_p-rank of the Hankel window of
f (homogeneous) and of  -n*d' + f  (an inhomogeneous solution; in world 1 the solution -n has rank 2).
Usage: python3 -I twisted_hankel.py D P X BASE
"""
from __future__ import annotations

import sys


def rank_mod_p(mat: list[list[int]], p: int) -> int:
    a = [[x % p for x in row] for row in mat]
    rk, ncol = 0, len(a[0])
    for c in range(ncol):
        piv = next((i for i in range(rk, len(a)) if a[i][c]), None)
        if piv is None:
            continue
        a[rk], a[piv] = a[piv], a[rk]
        inv = pow(a[rk][c], -1, p)
        a[rk] = [x * inv % p for x in a[rk]]
        for i in range(len(a)):
            if i != rk and a[i][c]:
                f = a[i][c]
                a[i] = [(x - f * y) % p for x, y in zip(a[i], a[rk])]
        rk += 1
    return rk


def main() -> None:
    d, p, x, base = (int(s) for s in sys.argv[1:5])
    inv3 = pow(3, -1, p)
    cache: dict[int, int] = {}

    def label(n: int) -> int:
        path, mult = [], []
        y = n
        while y not in cache:
            if y == base:
                cache[y] = 1
                break
            if len(path) > 5000:  # another cycle: label 0
                for z in path:
                    cache[z] = 0
                return cache[n]
            path.append(y)
            if y & 1:
                mult.append(2 * inv3 % p)
                y = (3 * y + d) // 2
            else:
                mult.append(2)
                y //= 2
        val = cache[y]
        for z, w in zip(reversed(path), reversed(mult)):
            val = val * w % p
            cache[z] = val
        return cache[n]

    # resonance check on the base cycle
    k = m = 0
    y = base
    while True:
        m += y & 1
        y = (3 * y + d) // 2 if y & 1 else y // 2
        k += 1
        if y == base:
            break
    assert (2**k - 3**m) % p == 0, "base cycle not resonant at p"
    top = 3 * x
    f = [0] + [label(n) for n in range(1, top + 1)]
    for n in range(1, top // 2):
        assert f[2 * n] == 2 * f[n] % p
        if 3 * n + (d + 3) // 2 <= top:
            assert 3 * f[2 * n + 1] % p == 2 * f[3 * n + (d + 3) // 2] % p
    ncol = x // 32
    hom = [[f[i + j] for j in range(ncol)] for i in range(x, 2 * x)]
    inhom = [[(-(i + j) * pow(d, -1, p) + f[i + j]) % p if d % p else f[i + j] for j in range(ncol)] for i in range(x, 2 * x)]
    support = sum(1 for n in range(x, 2 * x) if f[n])
    print(f"world 3x+{d}, p={p}, X={x}, cycle of {base} (k={k}, m={m}): support in [X,2X) = {support}/{x}, "
          f"columns = {ncol}, rank(f) = {rank_mod_p(hom, p)}, rank(inhom) = {rank_mod_p(inhom, p)}")


if __name__ == "__main__":
    main()
