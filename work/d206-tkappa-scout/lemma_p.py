"""Exact check of the Bohr-structure identity for B_l (Dingus206). Stdlib only, exact rationals.

For a confined word w = (e_0..e_{l-1}) with partial sums s_i, s = s_l, z(w) = 2^{-s} N(w) mod 3^l,
N(w) = sum_i 3^{l-1-i} 2^{s_i}.  Claim: for 0 <= q <= s,
  frac(2^{s-q} z / 3^l) = frac( sum_{i: s_i < q} (2^{-(q-s_i)} mod 3^{i+1}) / 3^{i+1}
                               + (2^{-q}/3) sum_{i: s_i >= q} 2^{s_i} 3^{-i} ),
and the second sum lies in an arc of length l 2^{-q-1} (window (-1,1)).  We check the identity for every
word, and report, for 2^q >= 4l, the number of (s, prefix) classes and the largest class.
Run: python3 -I lemma_p.py 12
"""
from __future__ import annotations

import math
import sys
from collections import Counter
from fractions import Fraction

SIG = math.log2(3.0)
WIN = -1.0


def words(ell: int) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []
    stack: list[tuple[int, ...]] = [(0,)]
    while stack:
        ss = stack.pop()
        i = len(ss) - 1
        if i == ell:
            out.append(ss)
            continue
        e = 0
        while True:
            e += 1
            d = (i + 1) * SIG - (ss[-1] + e)
            if d >= WIN + 2.0:
                continue
            if d <= WIN:
                break
            stack.append(ss + (ss[-1] + e,))
    return out


def main() -> None:
    ell = int(sys.argv[1])
    mod = 3**ell
    ws = words(ell)
    q = math.ceil(math.log2(4 * ell))
    bad = 0
    classes: Counter[tuple[int, tuple[int, ...]]] = Counter()
    arcs: dict[tuple[int, tuple[int, ...]], list[Fraction]] = {}
    for ss in ws:
        s = ss[ell]
        n = sum(3 ** (ell - 1 - i) * 2 ** ss[i] for i in range(ell))
        z = n * pow(2, -s, mod) % mod
        lhs = Fraction(pow(2, s - q, mod) * z % mod, mod)
        pre = tuple(x for x in ss[:ell] if x < q)
        first = sum(Fraction(pow(2, -(q - ss[i]), 3 ** (i + 1)), 3 ** (i + 1)) for i in range(ell) if ss[i] < q)
        second = Fraction(1, 3 * 2**q) * sum(Fraction(2 ** ss[i], 3**i) for i in range(ell) if ss[i] >= q)
        rhs = first + second
        if (lhs - rhs).denominator != 1:
            bad += 1
        key = (s, pre)
        classes[key] += 1
        arcs.setdefault(key, []).append(second)
    width = max(max(v) - min(v) for v in arcs.values())
    top = classes.most_common(1)[0][1]
    print(f"l={ell} words={len(ws)} q={q} identity failures={bad} classes={len(classes)} largest class={top} ({top / len(ws):.3f} of words)")
    print(f"  widest real arc inside a class = {float(width):.4f} (bound l*2^(-q-1) = {ell * 2 ** (-q - 1):.4f})")


main()
