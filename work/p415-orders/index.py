"""anton's joint-closure index formula (msg 1a212055), checked exactly.

Data: integers a_1..a_K (distinct), exponents A_1..A_K, rho_i = 2^{A_i}/3^i, B_i = (a_i, tB), Z_i = rho_i B_i.
E_d = {(F(B_1),..,F(B_K)) : F in Z[r,t], deg F <= d, F vanishes on A}, A = {0, Z_1..Z_K} (or without 0).
[Z^K : E_d] computed by exact integer row elimination (Euclid/HNF style): monomial rows, columns
[scaled A-values | B-values]; rows with zero A-part after eliminating the A-columns span E_d.
Compared with V = prod_{i<j}|a_i-a_j|, N_i = |2^{A_i} - 3^i|, g = gcd_{i<j}|a_i-a_j|.
Written from the statement in the chat post, not from any author code. Stdlib only.
"""
from __future__ import annotations

import os
import sys
from fractions import Fraction
from math import gcd, prod

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "p414-lap"))
from lap import odd_path  # noqa: E402


def eliminate(rows: list[list[int]], cols: range) -> tuple[list[list[int]], list[list[int]]]:
    """Euclid elimination on the given columns. Returns (pivot rows, rows zero on all `cols`)."""
    rows = [r for r in rows if any(r)]
    pivots = []
    for c in cols:
        while True:
            nz = [r for r in rows if r[c]]
            if len(nz) <= 1:
                break
            p = min(nz, key=lambda r: abs(r[c]))
            new = []
            for r in rows:
                if r is p or not r[c]:
                    new.append(r)
                else:
                    q = r[c] // p[c]
                    rr = [x - q * y for x, y in zip(r, p)]
                    if any(rr):
                        new.append(rr)
            rows = new
        nz = [r for r in rows if r[c]]
        if nz:
            pivots.append(nz[0])
            rows = [r for r in rows if not r[c]]
    return pivots, rows


def index_E(a: list[int], As: list[int], d: int, tB: int = 1, with0: bool = True,
            perturb: tuple[int, object] | None = None, aZ: list[int] | None = None, AZ: list[int] | None = None,
            tperturb: tuple[int, object] | None = None) -> int | None:
    K = len(a)
    aZ = a if aZ is None else aZ  # centre data may differ from B data (broken-input controls)
    AZ = As if AZ is None else AZ
    Zs = []
    for i in range(1, K + 1):
        rho = Fraction(2 ** AZ[i - 1], 3**i)
        Zs.append((rho * aZ[i - 1], rho * tB))
    if tperturb is not None:
        i, delta = tperturb
        Zs[i] = (Zs[i][0], Zs[i][1] + Fraction(delta))
    if perturb is not None:  # move one centre off: Z_i -> Z_i + (delta, 0)
        i, delta = perturb
        Zs[i] = (Zs[i][0] + Fraction(delta), Zs[i][1])
    Apts = ([(Fraction(0), Fraction(0))] if with0 else []) + Zs
    mons = [(l, k) for deg in range(d + 1) for l in range(deg + 1) for k in [deg - l]]  # r^l t^k
    rows = []
    for l, k in mons:
        row = []
        for (zr, zt) in Apts:
            val = zr**l * zt**k
            row.append(val)
        # clear denominators per column later
        row += [a[i] ** l * tB**k for i in range(K)]
        rows.append(row)
    nA = len(Apts)
    for c in range(nA):
        den = 1
        for r in rows:
            den = den * r[c].denominator // gcd(den, r[c].denominator)
        for r in rows:
            r[c] = int(r[c] * den)
    for r in rows:
        for c in range(nA, nA + K):
            r[c] = int(r[c])
    _, rest = eliminate(rows, range(nA))
    piv, rest2 = eliminate([r[nA:] for r in rest], range(K))
    if len(piv) < K:
        return None  # E_d not of full rank
    assert not any(any(r) for r in rest2)
    # pivots form an upper-triangular basis: index = |prod of diagonal|
    out = 1
    for j, r in enumerate(piv):
        assert all(x == 0 for x in r[:j]) and r[j]
        out *= abs(r[j])
    return out


def formula(a: list[int], As: list[int]) -> tuple[int, int, int]:
    K = len(a)
    diffs = [abs(a[i] - a[j]) for i in range(K) for j in range(i + 1, K)]
    V = prod(diffs)
    g = 0
    for x in diffs:
        g = gcd(g, x)
    Nprod = prod(abs(2 ** As[i] - 3 ** (i + 1)) for i in range(K))
    return V, Nprod, g


def path_data(x0: int, c: int, K: int) -> tuple[list[int], list[int]]:
    xs, es = odd_path(x0, c, K + 2)
    a = [(xs[i] + c) // 2 for i in range(1, K + 1)]
    As = [sum(es[:i]) for i in range(1, K + 1)]
    return a, As


def report(tag: str, a, As, dlist, **kw) -> list:
    V, Np, g = formula(a, As)
    base = V * Np
    res = []
    for d in dlist:
        idx = index_E(a, As, d, **kw)
        if idx is None:
            res.append((d, None, "rank-deficient"))
            continue
        lo = idx % base == 0
        hi = (g * base) % idx == 0 if g else False
        res.append((d, idx, f"idx/VN={Fraction(idx, base)} VN|idx={lo} idx|gVN={hi}"))
    print(f"{tag} K={len(a)} a={a} A={As} V={V} prodN={Np} g={g} VN={base}")
    for d, idx, s in res:
        print(f"   d={d}: idx={idx} {s}")
    return res


if __name__ == "__main__":
    for K in range(2, 8):
        a, As = path_data(27, 1, K)
        report("path27", a, As, [K - 1, K, K + 1, K + 2, 2 * K + 2])
