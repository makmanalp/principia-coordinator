"""Cycle invariants in 3x+d worlds (Pandoro312, stdlib only, exact integers).

T_d(n) = n/2 (n even), (3n+d)/2 (n odd), d odd, prime to 3.
For a cycle with parity word w (length S, K odd letters), started at its minimum:
  m      = number of maximal runs of 1s in the cyclic word (= local minima),
  Lam    = S ln2 - K ln3 (sign of d),
  y      = x_min/|d|,
  pat_l  = least number of factors in a cyclic factorization of w into powers
           u^e with u primitive, |u| <= l (bounded-parameter "pattern" size).
Checks the paper inequality |Lam| < sum over run-starts a of |d|/a * c_d  (see NOTE.md)
by computing the exact sum over odd elements and the run-start bound.
"""

from __future__ import annotations

import math
import sys
from functools import lru_cache


def step(n: int, d: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + d) // 2


def cycle_from(x: int, d: int, cap: int = 10**6) -> list[int] | None:
    """Return the cycle through x (rotated to start at its minimum), or None."""
    orbit = [x]
    y = step(x, d)
    while y != x:
        orbit.append(y)
        if len(orbit) > cap:
            return None
        y = step(y, d)
    i = orbit.index(min(orbit))
    return orbit[i:] + orbit[:i]


def find_cycles(d: int, nmax: int, steps: int = 20000) -> list[list[int]]:
    """All cycles of T_d reached from starts 1..nmax prime to d (positive integers)."""
    seen_min: dict[int, list[int]] = {}
    in_cycle: set[int] = set()
    for n0 in range(1, nmax + 1):
        if math.gcd(n0, d) != 1:
            continue
        n = n0
        path: dict[int, int] = {}
        for t in range(steps):
            if n in in_cycle:
                break
            if n in path:
                cyc = cycle_from(n, d)
                if cyc is not None:
                    seen_min[cyc[0]] = cyc
                    in_cycle.update(cyc)
                break
            path[n] = t
            n = step(n, d)
    return [seen_min[k] for k in sorted(seen_min)]


def word(cyc: list[int]) -> str:
    return "".join("1" if x % 2 else "0" for x in cyc)


def runs_of_ones(w: str) -> int:
    """Cyclic number of maximal runs of 1s."""
    if "0" not in w:
        return 1
    return sum(1 for i in range(len(w)) if w[i] == "1" and w[i - 1] == "0")


def primitive(u: str) -> bool:
    n = len(u)
    return all(not (n % p == 0 and u[:p] * (n // p) == u) for p in range(1, n))


def pattern_size(w: str, ell: int) -> int:
    """Least r such that some rotation of w = u1^e1 ... ur^er, u_i primitive, |u_i| <= ell.

    A factor u^e (e>=1) with the exponent free; adjacent factors may share u.
    Computed by DP over each rotation; O(S^2 * ell) per rotation -> use for S <= ~400.
    """
    S = len(w)
    best = S
    # only rotations starting at a block boundary matter; try rotations at run starts
    starts = [i for i in range(S) if w[i] != w[i - 1]] or [0]
    for s in starts:
        v = w[s:] + w[:s]

        @lru_cache(maxsize=None)
        def f(i: int, _v: str = v) -> int:
            if i == len(_v):
                return 0
            res = 10**9
            for l in range(1, ell + 1):
                u = _v[i : i + l]
                if len(u) < l or not primitive(u):
                    continue
                j = i + l
                while True:
                    res = min(res, 1 + f(j))
                    if _v[j : j + l] == u:
                        j += l
                    else:
                        break
            return res

        sys.setrecursionlimit(10000)
        best = min(best, f(0))
        f.cache_clear()
    return best


def invariants(cyc: list[int], d: int) -> dict[str, float | int | str]:
    w = word(cyc)
    S, K = len(w), w.count("1")
    lam = S * math.log(2) - K * math.log(3)
    xmin = cyc[0]
    # exact identity: Lam = sum_odd ln(1 + d/(3x))
    lam_sum = sum(math.log1p(d / (3 * x)) for x in cyc if x % 2)
    # run starts: odd elements preceded by an even element (or all, if no 0)
    starts = [cyc[i] for i in range(S) if cyc[i] % 2 and cyc[i - 1] % 2 == 0]
    if not starts:
        starts = [xmin]
    m = len(starts)
    harm = sum(xmin / x for x in cyc if x % 2)  # mass M = sum_odd xmin/x
    return {
        "d": d,
        "xmin": xmin,
        "y": xmin / abs(d),
        "S": S,
        "K": K,
        "m": m,
        "lam": lam,
        "lam_err": abs(lam - lam_sum),
        "runbound": sum(abs(d) / a for a in starts),
        "mass": harm,
        "w": w,
    }


if __name__ == "__main__":
    for d, nmax in [(-1, 3000), (5, 3000), (29, 30000), (1091, 200000)]:
        cycs = find_cycles(d, nmax)
        print(f"# world 3x{d:+d}: {len(cycs)} cycles from starts <= {nmax}")
        for c in cycs:
            inv = invariants(c, d)
            p1 = pattern_size(inv["w"], 1) if inv["S"] <= 400 else -1
            p3 = pattern_size(inv["w"], 3) if inv["S"] <= 400 else -1
            print(
                f"d={d} xmin={inv['xmin']} y={inv['y']:.3f} S={inv['S']} K={inv['K']} m={inv['m']}"
                f" lam={inv['lam']:.6g} y*|lam|={inv['y'] * abs(inv['lam']):.4f}"
                f" runbound={inv['runbound']:.4f} mass={inv['mass']:.3f} pat1={p1} pat3={p3}"
                f" lam_err={inv['lam_err']:.1e}"
            )
            if inv["S"] <= 140:
                print("   w =", inv["w"])
