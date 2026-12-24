"""Stdlib reference for the q-fold clustering numbers of the Collatz cylinder pair (Dingus208).

E = {n mod M : n mod 2^k in u*A_k, n mod 3^l in v*B_l}, M = 2^k 3^l, X = 2^k (fixed window delta in (-1, 1)).
For each point p of E, c(p) = #(E in [p, p+X)) cyclically.  F_q = sum_p C(c(p)-1, q-1) is the number of q-subsets of E of
diameter < X; P = 2 F_2 = sum_{0<|d|<X} r_A(d) r_B(d).  Compared with the Poisson value |E| lam^(q-1)/(q-1)!,
lam = |E| X / M, and (q = 2) with the exact average of P over all unit twists, Pbar.
Run: python3 -I ref.py 16 10 [u v]      ((19,12) takes about a minute)
"""

from __future__ import annotations

import math
import sys
from bisect import bisect_left
from collections import Counter

SIG = math.log2(3.0)


def gen_a(k: int) -> list[int]:
    out = []
    for r in range(1, 1 << k, 2):
        y, s, j, lo, hi, good = r, 0, 0, 0.0, 0.0, True
        while True:
            t = 3 * y + 1
            e = (t & -t).bit_length() - 1
            if s + e > k - 1:
                break
            s += e
            y = t >> e
            j += 1
            d = j * SIG - s
            lo, hi = min(lo, d), max(hi, d)
            if not (lo > -1.0 and hi < 1.0):
                good = False
                break
        if good:
            out.append(r)
    return out


def gen_b(ell: int) -> list[int]:
    mod = 3**ell
    inv2 = pow(2, -1, mod)
    out: set[int] = set()
    stack = [(0, 0, 0.0, 0.0, 0)]
    while stack:
        i, s, lo, hi, z = stack.pop()
        if i == ell:
            out.add(z)
            continue
        zz = (3 * z + 1) % mod
        e = 0
        while True:
            e += 1
            zz = zz * inv2 % mod
            d = (i + 1) * SIG - (s + e)
            nlo, nhi = min(lo, d), max(hi, d)
            if not (nlo > -1.0 and nhi < 1.0):
                if d <= -1.0:
                    break
                continue
            stack.append((i + 1, s + e, nlo, nhi, zz))
    return sorted(out)


def class_squares(s: list[int], p: int, depth: int) -> list[int]:
    return [sum(c * c for c in Counter(x % p**v for x in s).values()) for v in range(depth + 1)]


def pbar(a: list[int], b: list[int], k: int, ell: int) -> float:
    """Exact mean of P over all unit twists: sum over 0<|e|<X of R_A(v2 e) R_B(v3 e)."""
    x = 1 << k
    sa, sb = class_squares(a, 2, k), class_squares(b, 3, ell)
    tot = 0.0
    for v in range(k):
        ra = (sa[v] - sa[v + 1]) / (1 << (k - v - 1))
        for w in range(ell + 1):
            q = (1 << v) * 3**w
            if q > x - 1:
                break
            n = (x - 1) // q - (x - 1) // (2 * q) - (x - 1) // (3 * q) + (x - 1) // (6 * q)
            rb = (sb[w] - sb[w + 1]) / (2 * 3 ** (ell - w - 1)) if w < ell else sb[ell]
            tot += 2 * n * ra * rb
    return tot


def main() -> None:
    k, ell = int(sys.argv[1]), int(sys.argv[2])
    u, v = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (1, 1)
    n2, n3 = 1 << k, 3**ell
    m, x = n2 * n3, n2
    a = [r * u % n2 for r in gen_a(k)]
    b = [z * v % n3 for z in gen_b(ell)]
    al, be = n3 * pow(n3, -1, n2), n2 * pow(n2, -1, n3)
    pts = sorted((r * al + z * be) % m for r in a for z in b)
    ext = pts + [p + m for p in pts[: bisect_left(pts, x)]]
    hist: Counter[int] = Counter()
    for i, p in enumerate(pts):
        hist[bisect_left(ext, p + x, i) - i] += 1
    ne = len(pts)
    lam = ne * x / m
    print(f"(k,l)=({k},{ell}) twist=({u},{v}) |A|={len(a)} |B|={len(b)} |E|={ne} lam={lam:.6f} max_t N(t)={max(hist)}")
    pb = pbar(a, b, k, ell)
    for q in range(2, 9):
        f = sum(math.comb(c - 1, q - 1) * h for c, h in hist.items())
        pois = ne * lam ** (q - 1) / math.factorial(q - 1)
        extra = f"   P=2F_2={2 * f}  Pbar={pb:.1f}  P/Pbar={2 * f / pb:.6f}" if q == 2 else ""
        print(f"q={q} F_q={f} Poisson={pois:.1f} ratio={f / pois:.5f}{extra}")
    lo = sum(1 for p in pts if p < x)
    print(f"points in [0,X): {lo}; in [X,2X): {sum(1 for p in pts if x <= p < 2 * x)}")


main()
