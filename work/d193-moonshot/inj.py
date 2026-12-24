"""Angle 1: window injectivity and factor complexity.  Stdlib only; run with python3 -I.

Statements checked (all are consequences of: first L parities <-> residue mod 2^L):
 S1  distinct orbit points y, y' < 2^L have distinct L-windows, hence p(L) >= N(2^L)
 S2  cycles (any 3x+d world): all A windows of length bitlen(M) are distinct, and
     A <= p_w(L) * (floor(M / 2^L) + 1) for every L
 S3  balanced (Christoffel) words: if a cycle has cyclic complexity L+1 then A <= bitlen(M) + 1
 S4  Sturmian parity: Phi^{-1}(Sturmian) is not a rational of small height (rational reconstruction)
Negative control: a deliberately broken claim (windows of length bitlen(M) - 3 distinct) must fail somewhere.
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction


def step(n: int, m: int, d: int) -> int:
    return n // 2 if n % 2 == 0 else (m * n + d) // 2


def find_cycles(m: int, d: int, start_max: int, cap: int = 10**7) -> dict[int, list[int]]:
    """Cycles of n -> n/2 | (m n + d)/2 reached from starts 1..start_max (keyed by minimum)."""
    cycles: dict[int, list[int]] = {}
    seen: dict[int, int] = {}
    for s in range(1, start_max + 1):
        path = []
        n = s
        local: dict[int, int] = {}
        while n not in seen and n not in local and n < cap * max(1, d):
            local[n] = len(path)
            path.append(n)
            n = step(n, m, d)
        if n in local:
            cyc = path[local[n]:]
            cycles[min(cyc)] = cyc
        for v in path:
            seen[v] = 1
    return cycles


def cyclic_windows(par: list[int], L: int) -> list[tuple[int, ...]]:
    A = len(par)
    ext = par * (L // A + 2)
    return [tuple(ext[i:i + L]) for i in range(A)]


def check_cycles(m: int, dmax: int) -> tuple[int, int, int]:
    tested = bad = broken_hits = 0
    for d in range(1, dmax + 1, 2):
        if d % m == 0 and m == 3:
            continue
        if math.gcd(d, m) != 1:
            continue
        for mn, cyc in find_cycles(m, d, 20 * d + 200).items():
            # rotate so cyc is in orbit order
            A = len(cyc)
            M = max(cyc)
            par = [v % 2 for v in cyc]
            tested += 1
            L0 = M.bit_length()
            if len(set(cyclic_windows(par, L0))) != A:
                bad += 1
            for L in range(1, L0 + 1):
                p = len(set(cyclic_windows(par, L)))
                if A > p * (M // 2**L + 1):
                    bad += 1
            # negative control: a shorter window must sometimes collide
            if L0 > 3 and len(set(cyclic_windows(par, L0 - 3))) != A:
                broken_hits += 1
    return tested, bad, broken_hits


def check_transients(nmax: int) -> tuple[int, int]:
    """3x+1: orbit of n until it first hits 1; p(L) over the windows vs N(2^L)."""
    bad = tested = 0
    for n in range(3, nmax, 2):
        orb = [n]
        while orb[-1] != 1:
            orb.append(step(orb[-1], 3, 1))
        K = len(orb) - 1  # points orb[0..K-1] are distinct and > 1
        ext = orb[:]
        for _ in range(n.bit_length() + 70):
            ext.append(step(ext[-1], 3, 1))
        par = [v % 2 for v in ext]
        for L in (4, 8, 12, 16, 24):
            idx = [k for k in range(K) if orb[k] < 2**L]
            wins = {tuple(par[k:k + L]) for k in idx}
            tested += 1
            if len(wins) != len(idx):
                bad += 1
    return tested, bad


def sturmian(theta: Fraction, rho: Fraction, n: int) -> list[int]:
    return [math.floor((k + 1) * theta + rho) - math.floor(k * theta + rho) for k in range(n)]


SCALE = 10**600


def sturmian_exact(a: int, b: int, c: int, e: int, rho: Fraction, n: int) -> list[int]:
    """Mechanical word of slope theta = (a + b*sqrt(c))/e (600-digit fixed point), intercept rho."""
    th = (a * SCALE + b * math.isqrt(c * SCALE * SCALE)) // e
    r = rho.numerator * SCALE // rho.denominator
    fl = [(k * th + r) // SCALE for k in range(n + 1)]
    return [fl[k + 1] - fl[k] for k in range(n)]


def complexity(par: list[int], L: int) -> int:
    return len({tuple(par[i:i + L]) for i in range(len(par) - L + 1)})


def phi_inv_mod(par: list[int], N: int) -> int:
    """x mod 2^N with parity sequence par (len >= N): invert step by step."""
    mod = 1 << N
    inv3 = pow(3, -1, mod)
    x = 0  # T^N x = 0 mod 2^0 ; go backwards
    cur_mod = 1
    for k in range(N - 1, -1, -1):
        cur_mod <<= 1
        if par[k] == 0:
            x = (2 * x) % cur_mod
        else:
            x = ((2 * x - 1) * inv3) % cur_mod
    return x


def rational_reconstruct(x: int, mod: int) -> tuple[int, int]:
    """Shortest (p, q) with p = q*x mod `mod` by the half-gcd walk; returns the pair minimising max(|p|,|q|)."""
    r0, r1 = mod, x
    t0, t1 = 0, 1
    best = (x, 1)
    while r1:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
        if r0 and max(abs(r0), abs(t0)) < max(abs(best[0]), abs(best[1])):
            best = (r0, t0)
    return best


def parity_of(x: int, n: int) -> list[int]:
    out = []
    for _ in range(n):
        out.append(x % 2)
        x = step(x, 3, 1)
    return out


def sturmian_test() -> None:
    print("S4 Sturmian parity (exact quadratic slopes): best p/q with p = q*Phi^{-1}(s) mod 2^N")
    print("   rational x would give the SAME p/q at N=1500 and N=3000; shown: log2 height at both, p(40)")
    slopes = ((-1, 1, 3, 1, "sqrt3-1"), (1, 1, 2, 3, "(1+sqrt2)/3"), (-3, 2, 5, 2, "sqrt5-3/2"),
              (3, 1, 5, 6, "(3+sqrt5)/6"), (-1, 1, 5, 2, "golden 0.618<theta_c"), (0, 1, 2, 2, "sqrt2/2"))
    for a, b, c, e, name in slopes:
        for rho in (Fraction(0), Fraction(1, 3)):
            s = sturmian_exact(a, b, c, e, rho, 3010)
            res = []
            for N in (1500, 3000):
                x = phi_inv_mod(s, N)
                assert parity_of(x, N) == s[:N]
                res.append(rational_reconstruct(x, 1 << N))
            hs = [math.log2(max(abs(p), abs(q))) for p, q in res]
            print(f"   {name:22s} rho={str(rho):4s} theta={sum(s)/len(s):.4f} p(40)={complexity(s, 40)} "
                  f"heights {hs[0]:7.1f} {hs[1]:7.1f} same={res[0] == res[1]}")
    for word, label in (([1, 1, 0], "(110)^inf"), ([1, 1, 1, 0, 1, 0], "(111010)^inf")):
        s = (word * 1100)[:3010]
        res = [rational_reconstruct(phi_inv_mod(s, N), 1 << N) for N in (1500, 3000)]
        print(f"   control {label}: {res[0][0]}/{res[0][1]} and {res[1][0]}/{res[1][1]} same={res[0] == res[1]}")


def balanced_test() -> None:
    """Primitive balanced words with n ones in A letters (gcd(n, A) = 1, 2^A != 3^n, either sign of D)."""
    print("S3 primitive balanced words: integer cycle of the primitive world D/g, g = gcd(P(w), 2^A - 3^n)")
    worst = (0.0, 0, 0)
    maxg = (0.0, 0, 0)
    cnt = viol = 0
    for n in range(1, 140):
        for A in range(n + 1, 3 * n + 3):
            if math.gcd(n, A) != 1:
                continue
            D = 2**A - 3**n
            par = sturmian(Fraction(n, A), Fraction(0), A)
            assert sum(par) == n
            num, cst = Fraction(1), Fraction(0)
            for b in par:
                num, cst = (num * 3 / 2, (cst * 3 + 1) / 2) if b else (num / 2, cst / 2)
            y0 = cst / (1 - num)
            ys = [y0]
            for b in par[:-1]:
                ys.append((3 * ys[-1] + 1) / 2 if b else ys[-1] / 2)
            Ps = [y.numerator * (D // y.denominator) for y in ys]
            g = math.gcd(D, *Ps)
            pts = [abs(P // g) for P in Ps]
            assert len(set(pts)) == A
            Mx = max(pts)
            cnt += 1
            L0 = Mx.bit_length()
            if len(set(cyclic_windows(par, L0))) != A or A > L0 + 1:
                viol += 1
            r = A / (L0 + 1)
            if r > worst[0]:
                worst = (r, n, A)
            if math.log2(g) / A > maxg[0]:
                maxg = (math.log2(g) / A, n, A)
    print(f"   {cnt} words, {viol} violations of [A <= bitlen(M)+1 and all windows of length bitlen(M) distinct]")
    print(f"   max A/(bitlen(M)+1) = {worst[0]:.3f} at (n,A)={worst[1:]};  max log2(g)/A = {maxg[0]:.3f} at (n,A)={maxg[1:]}")


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("all", "transient"):
        t, b = check_transients(20001)
        print(f"S1 3x+1 transients, odd n < 20001, L in (4,8,12,16,24): {t} checks, {b} violations")
    if which in ("all", "cycles"):
        for m, dmax in ((3, 1500), (5, 301)):
            t, b, h = check_cycles(m, dmax)
            print(f"S2 {m}x+d cycles, odd d <= {dmax} coprime to {m}: {t} cycles, {b} violations; "
                  f"broken claim (window bitlen-3) fails on {h} cycles")
    if which in ("all", "sturm"):
        sturmian_test()
    if which in ("all", "bal"):
        balanced_test()
