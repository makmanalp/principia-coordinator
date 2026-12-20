"""Pandoro185: where the offset d enters the band clause of CycleBandSubdyadic (C11) and anton's 4.15 bound (C10).

Independent of pairs_v2.py: enumerates odd-exponent words (a_1..a_k), a_i >= 1, sum S <= SMAX, primitive
(least rotation, aperiodic). Each word w is a cycle of x -> (3x+d)/2^a in its own world d_w = D/g, where
D = 2^S - 3^k, P = sum_i 3^(k-1-i) 2^(a_1+..+a_i), g = gcd(P, |D|), x_0 = P/g (positive odd states).

For every primitive cycle with k >= 2 whose odd states satisfy xMax < 2 xMin (the hypothesis of
SturmianPacking.subdyadic_exact_rigidity) it tests, exactly in integers:
  (a) 2^(k-1) xMin^k < xMax^k             [rigidity part 1; Lean proof for d = 1]
  (b) 2 * 3^(k-2) <= xMax - xMin          [rigidity part 2; 3-adic packing]
  (c) 2 xMin < 57 |d| k^2                  [log gap <= |d| k / (3 xMin) times CF bound 2/(171 k); d-scaled]
  (c0) 2 xMin < 57 k^2                     [negative control: the d = 1 threshold with |d| dropped]
  (p) product identity 2^S prod x = prod (3x + d)  [sanity]
Bounds fixed in advance: SMAX = 20 (all k <= 20). Stdlib only. Exhaustive inside the bounds.
"""

from __future__ import annotations

import json
import sys
from math import gcd, log2
from typing import Any

SMAX = 20


def compositions(s: int, k: int) -> list[tuple[int, ...]]:
    if k == 1:
        return [(s,)]
    out: list[tuple[int, ...]] = []
    for a in range(1, s - k + 2):
        for rest in compositions(s - a, k - 1):
            out.append((a, *rest))
    return out


def primitive_canonical(w: tuple[int, ...]) -> bool:
    k = len(w)
    rots = [w[i:] + w[:i] for i in range(k)]
    if any(rots[i] == w for i in range(1, k)):
        return False  # periodic
    return w == min(rots)


def states(w: tuple[int, ...]) -> tuple[int, list[int]] | None:
    k, s = len(w), sum(w)
    D = 2**s - 3**k
    if D == 0:
        return None
    P, acc = 0, 0
    for i in range(k):
        P += 3 ** (k - 1 - i) * 2**acc
        acc += w[i]
    g = gcd(P, abs(D))
    d = D // g
    x = P // g
    xs = [x]
    for i in range(k - 1):
        num = 3 * xs[-1] + d
        assert num % 2 ** w[i] == 0
        xs.append(num // 2 ** w[i])
    assert (3 * xs[-1] + d) == 2 ** w[-1] * xs[0]
    if any(v % 2 == 0 for v in xs) or any(
        (3 * xs[i] + d) % 2 ** (w[i] + 1) == 0 for i in range(k)
    ):
        return None  # word is not the true exponent word (some state even or valuation exceeds a_i)
    return d, xs


def main() -> None:
    smax = int(sys.argv[1]) if len(sys.argv) > 1 else SMAX
    res: dict[str, dict[str, Any]] = {}
    seen: set[tuple[int, frozenset[int]]] = set()
    total = 0
    for s in range(2, smax + 1):
        for k in range(2, s + 1):
            for w in compositions(s, k):
                if not primitive_canonical(w):
                    continue
                st = states(w)
                if st is None:
                    continue
                d, xs = st
                if d % 3 == 0:
                    continue
                key = (d, frozenset(xs))
                if key in seen:
                    continue
                seen.add(key)
                total += 1
                lo, hi = min(xs), max(xs)
                prod_x, prod_3 = 1, 1
                for v in xs:
                    prod_x *= v
                    prod_3 *= 3 * v + d
                assert 2**s * prod_x == prod_3
                if not hi < 2 * lo:
                    continue
                sign = "d>0" if d > 0 else "d<0"
                r = res.setdefault(
                    sign,
                    {
                        "subdyadic cycles": 0,
                        "a fails": 0,
                        "b fails": 0,
                        "c fails": 0,
                        "c0 fails": 0,
                        "a witnesses": [],
                        "c0 witnesses": [],
                        "worst m/(|d|k^2)": [0.0],
                    },
                )
                r["subdyadic cycles"] += 1
                ok_a = 2 ** (k - 1) * lo**k < hi**k
                ok_b = 2 * 3 ** (k - 2) <= hi - lo
                ok_c = 2 * lo < 57 * abs(d) * k * k
                ok_c0 = 2 * lo < 57 * k * k
                for name, ok in (("a", ok_a), ("b", ok_b), ("c", ok_c), ("c0", ok_c0)):
                    if not ok:
                        r[f"{name} fails"] += 1
                if not ok_a and len(r["a witnesses"]) < 4:
                    r["a witnesses"].append([d, k, lo, hi])
                if not ok_c0 and len(r["c0 witnesses"]) < 3:
                    r["c0 witnesses"].append([d, k, lo, hi])
                q = lo / (abs(d) * k * k)
                if q > r["worst m/(|d|k^2)"][0]:
                    r["worst m/(|d|k^2)"] = [
                        round(q, 4),
                        d,
                        k,
                        lo,
                        hi,
                        round(lo / (abs(d) * (log2(abs(d)) + 2) ** 2), 4),
                    ]
    out = {"SMAX": smax, "distinct primitive cycles k>=2": total, "by sign": res}
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
