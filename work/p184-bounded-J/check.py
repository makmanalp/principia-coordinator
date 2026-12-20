"""Full clock-L contact check at one input v (stdlib, exact integers).

Contacts (part m-76b4c80045ee): T^i C(v) = T^j y with i, j <= L and y one of
  1;  0 < y < R(v) = 2^40 t(v);  B(p) = 2^63 p - 5 with 0 < p < t(v);
  C(w) = 2^67 w - 17 with w > 0 and (t(w), w) < (t(v), v).
small : slope census (slopes.py logic; exact slopes, sound pruning) -- valid for all large v in the class.
B     : clock j <= 63 -> B(p) = inverse of the fixed -5 word applied to T^i C(v);
        clock j > 63 -> y' = T^63 B(p) = 3^42 p - 5 is a neighbour at clock j-63, y' = -5 mod 3^42.
C     : clock j <= 67 -> fixed -17 word; j > 67 -> y'' = 3^43 w - 25 at clock j-67, y'' = -25 mod 3^43.
"""
from __future__ import annotations

import sys
from fractions import Fraction

sys.path.insert(0, "<repo>/work/p184-bounded-J")
from slopes import THETA, T  # noqa: E402
from nbhd import t  # noqa: E402


def word_data(x0: int, n: int) -> list[tuple[int, int]]:
    """For j <= n: (c_j, b_j) with T^j x = (3^b_j x + c_j) / 2^j along x0's parity word."""
    out = [(0, 0)]
    x, c, b = x0, 0, 0
    for j in range(n):
        if x % 2:
            c, b = 3 * c + 2**j, b + 1
            x = (3 * x + 1) // 2
        else:
            x = x // 2
        out.append((c, b))
    return out


W5 = word_data(-5, 63)
W17 = word_data(-17, 67)


def backward(root: int, depth: int, skip: int | None, cap: int):
    """All y with T^d y = root, 1 <= d <= depth, not through skip at the first step; prune by cap."""
    stack = [(root, 0)]
    while stack:
        y, d = stack.pop()
        if d:
            yield y, d
        if d == depth:
            continue
        e = depth - d
        if y * 2**e > (cap + 1) * 3**e:
            continue
        preds = [2 * y]
        if y % 3 == 2:
            preds.append((2 * y - 1) // 3)
        for q in preds:
            if d == 0 and q == skip:
                continue
            stack.append((q, d + 1))


def check(v: int, L: int) -> dict[str, list]:
    tv = t(v)
    Cv = 2**67 * v - 17
    z, a = [Cv], [0]
    for _ in range(L):
        x = z[-1]
        z.append(T(x))
        a.append(a[-1] + x % 2)
    hits: dict[str, list] = {"one": [], "small": [], "B": [], "C": []}
    minz = min(z)
    if minz <= 2:
        hits["one"].append(minz)
    # small: slope census
    for i in range(L + 1):
        skip = z[i - 1] if i > 0 else None
        stack = [(z[i], 0, 0)]
        while stack:
            y, j, b = stack.pop()
            s = Fraction(2**j * 3**a[i], 2**i * 3**b)
            if j and s < THETA:
                hits["small"].append((i, j, b))
            if j == L or s * Fraction(2 ** (L - j), 3 ** (L - j)) > THETA:
                continue
            preds = [(2 * y, 0)]
            if y % 3 == 2:
                preds.append(((2 * y - 1) // 3, 1))
            for q, odd in preds:
                if j == 0 and q == skip:
                    continue
                stack.append((q, j + 1, b + odd))
    # B, fixed word part
    for i in range(L + 1):
        for j in range(min(L, 63) + 1):
            c, b = W5[j]
            num = 2**j * z[i] - c
            if num % 3**b == 0:
                y = num // 3**b
                if (y + 5) % 2**63 == 0:
                    p = (y + 5) // 2**63
                    if 0 < p < tv:
                        hits["B"].append((i, j, p))
    # C, fixed word part
    for i in range(L + 1):
        for j in range(min(L, 67) + 1):
            c, b = W17[j]
            num = 2**j * z[i] - c
            if num % 3**b == 0:
                y = num // 3**b
                if (y + 17) % 2**67 == 0:
                    w = (y + 17) // 2**67
                    if w > 0 and (t(w), w) < (tv, v):
                        hits["C"].append((i, j, w))
    # B, j > 63: y' = 3^42 p - 5 at clock <= L-63
    if L > 63:
        cap = 3**42 * tv
        for i in range(L + 1):
            skip = z[i - 1] if i > 0 else None
            cands = list(backward(z[i], L - 63, skip, cap))
            for y, d in cands:
                if (y + 5) % 3**42 == 0:
                    p = (y + 5) // 3**42
                    if 0 < p < tv:
                        hits["B"].append((i, 63 + d, p))
    # C, j > 67
    if L > 67:
        cap = 3**43 * v
        for i in range(L + 1):
            skip = z[i - 1] if i > 0 else None
            cands = list(backward(z[i], L - 67, skip, cap))
            for y, d in cands:
                if (y + 25) % 3**43 == 0:
                    w = (y + 25) // 3**43
                    if w > 0 and (t(w), w) < (tv, v):
                        hits["C"].append((i, 67 + d, w))
    return hits
