"""Independent check of n-64e333056a (alfredrossi): 5-adic examples and 7-adic sharp paths.

Written from the note's definitions, not from any author code. Stdlib only. Run: python3 -I check.py
Definitions (n-b4e668349e / n-5f80078fa9): odd path x_0 -> x_1 -> ... with 2^{e_i} x_{i+1} = 3x_i + 1,
A_i = sum_{j<i} e_j, a_i = (x_i+1)/2, w_i = 3^i/2^{A_i}, t_i = 1/w_i (i = 1..K), u_i = e_i - 1.
e = c(t)_(2) * c(w)_odd, c(u) = numerator of the rational gcd of the nonconstant coefficients of the
degree < K interpolant f_u(u_i) = a_i.
"""

from __future__ import annotations

import sys
from fractions import Fraction
from math import gcd


def v(p: int, n: int) -> int:
    if n == 0:
        return 10**9
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def vq(p: int, x: Fraction) -> int:
    return v(p, x.numerator) - v(p, x.denominator)


def odd_path(x0: int, K: int) -> tuple[list[int], list[int]]:
    xs, es = [x0], []
    x = x0
    for _ in range(K):
        y = 3 * x + 1
        e = (y & -y).bit_length() - 1
        x = y >> e
        xs.append(x)
        es.append(e)
    return xs, es


def interp_coeffs(nodes: list[Fraction], vals: list[Fraction]) -> list[Fraction]:
    """Monomial coefficients of the degree < len(nodes) interpolant (Newton, then expand)."""
    n = len(nodes)
    dd = list(vals)
    newton = [dd[0]]
    for j in range(1, n):
        dd = [(dd[i + 1] - dd[i]) / (nodes[i + j] - nodes[i]) for i in range(n - j)]
        newton.append(dd[0])
    coeffs = [Fraction(0)] * n
    basis = [Fraction(1)]  # prod_{i<j} (z - nodes[i])
    for j in range(n):
        for k, b in enumerate(basis):
            coeffs[k] += newton[j] * b
        nb = [Fraction(0)] * (len(basis) + 1)
        for k, b in enumerate(basis):
            nb[k + 1] += b
            nb[k] -= nodes[j] * b
        basis = nb
    return coeffs


def rat_gcd_num(xs: list[Fraction]) -> int:
    g = 0
    for x in xs:
        g = gcd(g, x.numerator)
    return g  # numerator of gcd(num)/lcm(den) in lowest terms is gcd of numerators (each in lowest terms)


def e_factor(a: list[int], As: list[int]) -> tuple[int, int]:
    K = len(a)
    w = [Fraction(3**i, 2 ** As[i - 1]) for i in range(1, K + 1)]
    t = [1 / x for x in w]
    va = [Fraction(x) for x in a]
    ct = rat_gcd_num(interp_coeffs(t, va)[1:])
    cw = rat_gcd_num(interp_coeffs(w, va)[1:])
    two = 1 << v(2, ct)
    odd = cw >> v(2, cw)
    g = 0
    for i in range(K):
        for j in range(i + 1, K):
            g = gcd(g, a[i] - a[j])
    return two * odd, g


def data(x0: int, K: int) -> tuple[list[int], list[int], list[int], list[int]]:
    xs, es = odd_path(x0, K)
    a = [(xs[i] + 1) // 2 for i in range(1, K + 1)]
    As = [sum(es[:i]) for i in range(1, K + 1)]
    return xs, es, a, As


def part1() -> None:
    print("== Part 1: tests at 5 ==")
    for x0, K, h, r in [(43289359, 4, 2, 1), (557446308393367446658720338500159, 6, 2, 2)]:
        xs, es, a, As = data(x0, K)
        e, g = e_factor(a, As)
        u = [es[i] - 1 for i in range(K)]
        # Delta_h^r u_1
        d = u[1:]
        for _ in range(r):
            d = [d[i + h] - d[i] for i in range(len(d) - h)]
        print(f"x0={x0} K={K} outputs={xs[1:]} counts={es} g={g} e={e} "
              f"Delta_{h}^{r} u_1={d[0]} v5={v(5, d[0])} all diffs order r={d}")


def dlog8_mult3(target: int, L: int) -> int:
    """Least u >= 0, 3 | u, with 2^u == target mod 7^L (target == 1 mod 7)."""
    mod = 7**L
    assert target % 7 == 1
    y, u = 1, 0
    for _ in range(7 ** (L - 1)):
        if y == target % mod:
            return u
        y = y * 8 % mod
        u += 3
    raise ValueError("no discrete log")


def construct(K: int) -> tuple[int, list[int], int, int]:
    q = (K - 1) // 6
    vq_fact = sum(v(7, j) for j in range(1, q + 1))
    L = q + vq_fact + 2
    P = L + 10
    mod = 7**P
    inv = lambda x: pow(x, -1, mod)  # noqa: E731
    lam = 3 * inv(2) % mod
    f = lambda z: 7 * z * z % mod  # noqa: E731
    z = [None, lam]
    for i in range(1, K):
        zi = z[i]
        phi = lam * zi % mod
        for _ in range(P + 2):  # contraction: Phi = lam z (1 - 2 f(Phi)) / (1 - 3 f(z))
            phi = lam * zi * (1 - 2 * f(phi)) * inv((1 - 3 * f(zi)) % mod) % mod
        z.append(phi)
    us = []
    for i in range(1, K):
        ratio = (1 - 3 * f(z[i])) * inv((1 - 2 * f(z[i + 1])) % mod) % mod
        us.append(dlog8_mult3(ratio % 7**L, L))
    es = [1] + [1 + u for u in us]
    AK = sum(es)
    # residue of x0 mod 2^{AK+1}: 2^{AK} x_K = 3^K x0 + sum_j 3^{K-1-j} 2^{A_j}, x_K odd
    M2 = 1 << (AK + 1)
    Aj = [sum(es[:j]) for j in range(K)]
    C = sum(3 ** (K - 1 - j) << Aj[j] for j in range(K))
    x2 = ((1 << AK) - C) * pow(3**K, -1, M2) % M2
    M7 = 7**L
    # CRT with x0 == 20 mod 7^L
    x0 = x2 + M2 * ((20 - x2) * pow(M2, -1, M7) % M7)
    while x0 <= 0:
        x0 += M2 * M7
    return x0, es, L, AK


def interp_v7(a: list[int], As: list[int], P: int = 60) -> int:
    """min v_7 of nonconstant coefficients of f_w, computed on residues mod 7^P (exact Fractions)."""
    mod = 7**P
    K = len(a)
    w = [3**i * pow(2, -As[i - 1], mod) % mod for i in range(1, K + 1)]
    co = interp_coeffs([Fraction(x) for x in w], [Fraction(x % mod) for x in a])
    return min(vq(7, c) for c in co[1:])


def part2(Ks: list[int], full_e_upto: int) -> None:
    print("== Part 2: sharp 7-adic paths ==")
    for K in Ks:
        x0, es_pres, L, AK = construct(K)
        xs, es, a, As = data(x0, K)
        ok_counts = es == es_pres
        distinct = len(set(xs[: K + 1])) == K + 1
        mod7 = 7
        wsq = [(3**i * pow(2, -As[i - 1], 7)) ** 2 % 7 for i in range(1, K + 1)]  # w_i^2 mod 7
        u = {i: es[i] - 1 for i in range(1, K)}
        checks = fails = 0
        detail = []
        r = 1
        while 1 + 6 * r <= K - 1:
            d = dict(u)
            for _ in range(r):
                d = {i: d[i + 6] - d[i] for i in d if i + 6 in d}
            for i, val in sorted(d.items()):
                checks += 1
                vv = v(7, val)
                good = vv == r and (val // 7**r) % mod7 == wsq[i - 1]
                if not good:
                    fails += 1
                    detail.append((r, i, val, vv))
            r += 1
        v7e = interp_v7(a, As)
        v7a = min(v(7, x) for x in a)
        line = (f"K={K} L={L} A_K={AK} counts_ok={ok_counts} distinct={distinct} x0_bits={x0.bit_length()} "
                f"checks={checks} fails={fails} v7(min nonconst coeff f_w)={v7e} min v7(a_i)={v7a}")
        if K <= full_e_upto:
            e, g = e_factor(a, As)
            line += f" e={e} g={g}"
        if K == 8:
            line += f" counts={es}"
        print(line, detail[:5])


if __name__ == "__main__":
    part1()
    Ks = [int(s) for s in sys.argv[1:]] or [8, 9, 14]
    part2(Ks, full_e_upto=14)
