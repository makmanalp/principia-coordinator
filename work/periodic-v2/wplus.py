"""Positive-d worlds whose unit cycle sits above the verified range (periodic-v2, Dingus145).

Stdlib, exact integers. For a convergent A/k of log2(3) with D = 2^A - 3^k > 0, take the balanced
(Christoffel) parity word with k odd letters among A. In 3x+D its cycle points are x_i = P(rotation i)
(T^A x = (3^k x + D P)/2^A).  Dividing by g = gcd(D, all x_i) gives a unit cycle of 3x+d, d = D/g.
Checks: the points really form a cycle of step(.,d); all positive and prime to d; min against 2^68, 2^71;
the threshold m <= d k / (3 Lambda) (catalogue E3); the band ratio max/min.
Also a brute check on (8,5) that the balanced word has the largest minimum among all words of that (A,k).
"""
from __future__ import annotations

import itertools
import json
import math
from fractions import Fraction


def step(n: int, d: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + d) // 2


def word_P(word: tuple[int, ...]) -> int:
    """b with T_d^A(x) = (3^k x + d*b)/2^A along the word (word[0] is the first step; 1 = odd step)."""
    b = 0
    for e, bit in enumerate(word):
        if bit:
            b = 3 * b + 2**e
    return b


def balanced(A: int, k: int) -> tuple[int, ...]:
    return tuple(((i + 1) * k) // A - (i * k) // A for i in range(A))


def cycle_of_word(w: tuple[int, ...]) -> tuple[int, int, list[int]]:
    A, k = len(w), sum(w)
    D = 2**A - 3**k
    xs = None
    for rot in range(A):
        r = w[rot:] + w[:rot]
        x = word_P(r)  # fixed point of the word map in world D; parity verified below
        y, ok = x, True
        for b in r:
            if y % 2 != b:
                ok = False
                break
            y = step(y, D)
        if ok and y == x:
            xs = [x]
            y = step(x, D)
            while y != x:
                xs.append(y)
                y = step(y, D)
            break
    if xs is None:
        raise ValueError("no rotation verified")
    g = D
    for x in xs:
        g = math.gcd(g, x)
    return D // g, g, [x // g for x in xs]


def report(A: int, k: int) -> dict[str, object]:
    w = balanced(A, k)
    d, g, xs = cycle_of_word(w)
    assert all(math.gcd(x, d) == 1 for x in xs) and all(x > 0 for x in xs)
    y = xs[0]
    for _ in range(len(xs)):
        y = step(y, d)
    assert y == xs[0]
    m, X = min(xs), max(xs)
    lam = A * math.log(2) - k * math.log(3)
    return {
        "A": A, "k": k, "d_sign": "+" if d > 0 else "-", "log2_d": round(math.log2(abs(d)), 3),
        "gcd_removed": g, "period": len(xs), "log2_min": round(math.log2(m), 3),
        "min_gt_2^68": m > 2**68, "min_gt_2^71": m > 2**71,
        "m_over_d": float(Fraction(m, abs(d))), "threshold_d_k_over_3Lambda_over_m": abs(d) * k / (3 * abs(lam)) / m
        if abs(d).bit_length() < 900 else float(Fraction(abs(d) * k, m)) / (3 * abs(lam)),
        "max_over_min": float(Fraction(X, m)), "d": d if abs(d) < 10**30 else None, "min": m if m < 10**30 else None,
    }


def brute_max_min(A: int, k: int) -> tuple[int, bool]:
    best, best_w = -1, None
    seen: set[tuple[int, ...]] = set()
    for ones in itertools.combinations(range(A), k):
        w = tuple(1 if i in ones else 0 for i in range(A))
        c = min(w[i:] + w[:i] for i in range(A))
        if c in seen or len({w[i:] + w[:i] for i in range(A)}) < A:
            continue
        seen.add(c)
        D = 2**A - 3**k
        xs = []
        # points in world D for every rotation: solve by the reversed-P candidate
        try:
            d, g, pts = cycle_of_word(w)
        except ValueError:
            continue
        mD = min(pts) * g  # minimum in world D (comparable across words)
        if mD > best:
            best, best_w = mD, c
    bal = balanced(A, k)
    return best, best_w == min(bal[i:] + bal[:i] for i in range(A))


if __name__ == "__main__":
    out = {"convergents": [report(A, k) for (A, k) in [(2, 1), (8, 5), (65, 41), (485, 306), (3, 2), (19, 12), (84, 53)]]}
    out["brute_8_5_balanced_has_max_min"] = brute_max_min(8, 5)
    out["brute_19_12_balanced_has_max_min"] = brute_max_min(19, 12)
    print(json.dumps(out, indent=1))
