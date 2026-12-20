"""Exact replay of anton's mixed-sign (+,+,-) primitive-count descent (msgs b6a9256b, eb345ce1;
coordinates of n-0a52d4bb96 p.3).  Stdlib only, exact integers / Fractions.  Dingus159, 20 Dec 2026.

Row 'odd' : marks = odd shortcut inputs,  V = X,     rho = 2,   alpha = 3.
Row 'even': marks = even shortcut inputs, V = X + 1, rho = 2/3, alpha = 1/3.
Between marks: V_{i+1} = alpha * rho^(-g_i) * (V_i + kappa), kappa = 1/3 (odd) or 1 (even).

Hypotheses for parameters (h, a, r, b), 1 <= h, r <= n-1:
  (S) alpha^h rho^(-a) > 1 and alpha^r rho^(-b) > 1   (odd: 2^a < 3^h; even: 2^a < 3^(a-h))
  (M) for every i: t_{i+h} - t_i = a  or  t_i - t_{i-r} = b
  (G) g_{i+h} + g_{i-r} - g_i >= 1 for every i
New dates t'_i = t_{i+h} + t_{i-r} - t_i + b - a.

Values are computed independently of the numerator identity: as the rational fixed point of the
composed affine maps x -> x/2, x -> (3x+1)/2 along the binary word.
"""
from __future__ import annotations

import cmath
import math
import sys
from fractions import Fraction as F

ROWS = ("odd", "even")


def word_from_gaps(g: list[int], row: str) -> str:
    if row == "odd":
        return "".join("1" + "0" * (x - 1) for x in g)
    return "".join("0" + "1" * (x - 1) for x in g)


def gaps_of(word: str, row: str) -> tuple[list[int], int]:
    """Cyclic gaps between marks; returns (gaps, rotation offset of the first mark)."""
    m = "1" if row == "odd" else "0"
    pos = [i for i, c in enumerate(word) if c == m]
    P = len(word)
    g = [(pos[(j + 1) % len(pos)] - pos[j]) % P or P for j in range(len(pos))]
    return g, pos[0]


def values(word: str) -> list[F]:
    """Rational cycle of the shortcut map on this parity word: x_j before letter j."""
    A, B, den = 1, 0, 1  # x -> (A x + B)/den
    for c in word:
        if c == "1":
            A, B, den = 3 * A, 3 * B + den, 2 * den
        else:
            den = 2 * den
    x = F(B, den - A)
    out = []
    for c in word:
        out.append(x)
        x = (3 * x + 1) / 2 if c == "1" else x / 2
    assert x == out[0]
    return out


def marked_values(word: str, row: str) -> list[F]:
    v = values(word)
    if row == "odd":
        return [v[i] for i, c in enumerate(word) if c == "1"]
    return [v[i] + 1 for i, c in enumerate(word) if c == "0"]


def is_primitive(word: str) -> bool:
    P = len(word)
    return all(word != word[k:] + word[:k] for k in range(1, P) if P % k == 0)


def canon(word: str) -> str:
    return min(word[k:] + word[:k] for k in range(len(word)))


def grows(row: str, h: int, a: int) -> bool:
    """(S): alpha^h rho^(-a) > 1."""
    if row == "odd":
        return 2**a < 3**h
    return a > h and 2**a < 3 ** (a - h)


def rho_pow(row: str, e: int) -> F:
    return F(2) ** e if row == "odd" else F(2, 3) ** e


def candidates(g: list[int], row: str, need_S: bool = True, need_G: bool = True):
    """All (h, a, r, b) with (M) and optionally (S), (G).  Yields (h, a, r, b, gnew)."""
    n = len(g)
    P = sum(g)
    t = [0] * (2 * n + 1)
    for i in range(2 * n):
        t[i + 1] = t[i] + g[i % n]
    full = (1 << n) - 1
    fw: list[tuple[int, int, int]] = []  # (h, a, mask of i with S_h(i) = a)
    bw: list[tuple[int, int, int]] = []  # (r, b, mask of i with t_i - t_{i-r} = b)
    for h in range(1, n):
        spans = [t[i + h] - t[i] for i in range(n)]
        for a in set(spans):
            if need_S and not grows(row, h, a):
                continue
            mf = 0
            mb = 0
            for i in range(n):
                if spans[i] == a:
                    mf |= 1 << i
                    mb |= 1 << ((i + h) % n)  # backward span ending at i+h, lag h
            fw.append((h, a, mf))
            bw.append((h, a, mb))
    for h, a, mf in fw:
        for r, b, mb in bw:
            if mf | mb != full:
                continue
            gn = [g[(i + h) % n] + g[(i - r) % n] - g[i] for i in range(n)]
            if need_G and min(gn) < 1:
                continue
            yield h, a, r, b, gn
    return P


def verify(g: list[int], row: str, h: int, a: int, r: int, b: int) -> dict:
    """Replay every step of the argument on one instance.  Exact."""
    n = len(g)
    P = sum(g)
    word = word_from_gaps(g, row)
    K = word.count("1")
    D = 2**P - 3**K
    t = lambda i: (i // n) * P + sum(g[: i % n])  # noqa: E731
    V = marked_values(word, row)
    res: dict = {"n": n, "P": P, "K": K, "D": D}
    res["S"] = grows(row, h, a) and grows(row, r, b)
    res["M"] = all(t(i + h) - t(i) == a or t(i) - t(i - r) == b for i in range(n))
    gn = [g[(i + h) % n] + g[(i - r) % n] - g[i] for i in range(n)]
    res["G"] = min(gn) >= 1
    tn = lambda i: t(i + h) + t(i - r) - t(i) + b - a  # noqa: E731
    # three-term power identity, divided by rho^{t_i}
    res["identity"] = all(
        rho_pow(row, tn(i) - t(i))
        == rho_pow(row, t(i + h) - a - t(i)) + rho_pow(row, t(i - r) + b - t(i)) - 1
        for i in range(n)
    )
    res["gnew"] = gn
    if not res["G"]:
        return res
    wn = word_from_gaps(gn, row)
    res["same_counts"] = len(wn) == P and wn.count("1") == K
    res["primitive_old"] = is_primitive(word)
    res["primitive_new"] = is_primitive(wn)
    Vn = marked_values(wn, row)
    # value formula V'_i = A V_{i+h} + B V_{i-r} - (A+B-1) V_i
    ok = True
    for i in range(n):
        A = rho_pow(row, t(i + h) - a - tn(i))
        B = rho_pow(row, t(i - r) + b - tn(i))
        ok &= Vn[i] == A * V[(i + h) % n] + B * V[(i - r) % n] - (A + B - 1) * V[i]
    res["value_formula"] = ok
    m = min(V)
    i0 = (V.index(m) - h) % n
    res["fwd_at_i0"] = t(i0 + h) - t(i0) == a
    res["bwd_at_i0"] = t(i0) - t(i0 - r) == b
    res["growth_back"] = V[(i0 - r) % n] < V[i0]
    Bc = rho_pow(row, a - (t(i0 + h) - t(i0)))
    res["step_value"] = Vn[i0] == m + Bc * (V[(i0 - r) % n] - V[i0])
    res["step_below"] = Vn[i0] < m
    res["min_old"], res["min_new"] = min(values(word)), min(values(wn))
    res["descent"] = res["min_new"] < res["min_old"]
    res["absmin_old"] = min(abs(x) for x in values(word))
    res["absmin_new"] = min(abs(x) for x in values(wn))
    res["new_word"] = canon(wn)
    res["rotation"] = canon(wn) == canon(word)
    # Fourier modes of the normalized operator lam^h rho^-a S^h + lam^-r rho^b S^-r - I
    lam = (2.0 if row == "odd" else 2.0 / 3.0) ** (P / n)
    rr = 2.0 if row == "odd" else 2.0 / 3.0
    c1, c2 = lam**h * rr ** (-a), lam ** (-r) * rr**b
    res["min_mode"] = min(
        abs(c1 * cmath.exp(2j * math.pi * h * j / n) + c2 * cmath.exp(-2j * math.pi * r * j / n) - 1)
        for j in range(n)
    )
    res["val1"], res["val2"] = F(h * P, n) - a, b - F(r * P, n)
    return res


def lyndon(P: int):
    """Binary Lyndon words of length exactly P (Duval), as strings."""
    w = [-1]
    while w:
        w[-1] += 1
        if len(w) == P:
            yield "".join(map(str, w))
        m = len(w)
        while len(w) < P:
            w.append(w[-m])
        while w and w[-1] == 1:
            w.pop()


def reducible(word: str, row: str):
    g, _ = gaps_of(word, row)
    for c in candidates(g, row):
        return g, c
    return None


def kcrit(P: int) -> int:
    K = 0
    while 3 ** (K + 1) < 2**P:
        K += 1
    return K


if __name__ == "__main__":
    # tiny self-test: the 3x+5 pair 23-cycle (11010) -> 19-cycle (11100) through the even row
    g, _ = gaps_of("11010", "even")
    got = list(candidates(g, "even"))
    print("even-row candidates of 11010:", got)
    for h, a, r, b, gn in got:
        v = verify(g, "even", h, a, r, b)
        print({k: str(x) for k, x in v.items()})
    sys.exit(0)
