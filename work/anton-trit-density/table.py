"""Tables for the README: main table, per-ancestor split, minimum price, upper bounds, controls."""

from __future__ import annotations

import argparse
import math
import sys
import time
from fractions import Fraction

sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from tritdensity import Sweep, local, odd_step, upper


def beta_single(m: int, i: int, r: int, y: int = 1) -> Fraction:
    """Haar mass of the witness set of ONE ancestor with price 2^m/3^i (anton's split), truncated at r."""
    sw = Sweep(i, r, 1)
    sw.run({(y % 3**r, (1 << m) % 3**r): (m, y)})
    return Fraction(sw.covered, 3**r)


def main_table(imax: int, rs: list[int], imin: int = 1) -> None:
    print("## main table: L_i(r) at x0=1 (exact rational lower bound for p_i)")
    print("i | " + " | ".join(f"r={r}" for r in rs))
    for i in range(imin, imax + 1):
        cells = []
        for r in rs:
            sw, _anc, inside = local(1, i, r)
            assert not inside
            cells.append(f"{sw.covered / 3**r:.6f}")
        print(f"{i} | " + " | ".join(cells), flush=True)


def split_table(i: int, r: int, top: int) -> None:
    sw, anc, _ = local(1, i, r)
    L = Fraction(sw.covered, 3**r)
    print(f"## per-ancestor split at x0=1, i={i}, r={r}: union L = {float(L):.6f}, ancestors with d<(3/2)^r: {len(anc)}")
    print("y | S^i y | k | m | d=2^m/3^i | A_y(i) | beta_r(d) alone | share of union (cheapest witness)")
    rows = []
    sbeta = Fraction(0)
    memo: dict[int, Fraction] = {}
    for y, m, v, k in anc:
        if m not in memo:
            memo[m] = beta_single(m, i, r)
        b = memo[m]
        sbeta += b
        A = v * 2 ** (m - k) / 3**i
        rows.append((float(b), y, v, k, m, 2**m / 3**i, A, sw.by_tag.get(y, 0) / 3**r))
    rows.sort(reverse=True)
    for b, y, v, k, m, dd, A, sh in rows[:top]:
        print(f"{y} | {v} | {k} | {m} | {dd:.3f} | {A:.3f} | {b:.6f} | {sh:.6f}")
    print(f"sum_y beta_r(d_y) = {float(sbeta):.6f} (union bound; overlap factor {float(sbeta / L) if L else 0:.3f})")
    # check: beta depends only on m (price), not on y
    if len(anc) >= 2:
        ms = {}
        for y, m, v, k in anc:
            ms.setdefault(m, []).append(y)
        for m, ys in ms.items():
            if len(ys) >= 2:
                b2 = beta_single(m, i, r, ys[1])
                print(f"check beta depends only on price: m={m}, y={ys[0]} vs y={ys[1]}: {memo[m] == b2}")
                break


def min_price(imax: int, ymax: int) -> None:
    """D_i = min over odd y>0 of d_y(i) = 2^(k+E_y(i))/3^i, x0 = 1.  Exact if 2*D_i < ymax (d_y > y/2)."""
    best = [(math.inf, 0)] * (imax + 1)
    l2, l3 = math.log(2), math.log(3)
    for y in range(1, ymax + 1, 2):
        v, e = y, 0
        for i in range(1, imax + 1):
            v, f = odd_step(v, 1)
            e += f
            m = e + v.bit_length() - 1
            ld = m * l2 - i * l3
            if ld < best[i][0]:
                best[i] = (ld, y)
    print(f"## minimum price D_i = min_y d_y(i) at x0=1 (scan of odd y <= {ymax}; exact where 2 D_i < {ymax})")
    print("i | D_i | argmin y | log_{3/2} D_i | certified")
    for i in list(range(1, 21)) + list(range(25, imax + 1, 5)):
        ld, y = best[i]
        D = math.exp(ld)
        print(f"{i} | {D:.3f} | {y} | {ld / math.log(1.5):.2f} | {'yes' if 2 * D < ymax else 'no'}")


def upper_table(iis: list[int], r: int, ymax: int) -> None:
    print(f"## brackets at x0=1: L_i(r={r}) <= p_i <= U_i (U = L + sum_y d_y^-2 P(T>r) + tail, y <= {ymax})")
    print("i | L | U")
    for i in iis:
        sw, _a, _ = local(1, i, r)
        U = upper(1, i, r, sw.covered, ymax)
        print(f"{i} | {sw.covered / 3**r:.6f} | {U:.6f}", flush=True)


def controls(rs: list[int]) -> None:
    print("## positive odd base points not in B (x0 = 3, 7, 9 vs 1), L_i(r)")
    for x0 in (1, 3, 7, 9):
        for r in rs:
            cells = []
            for i in (2, 4, 6, 8, 10, 12):
                sw, anc, inside = local(x0, i, r)
                cells.append("IN B" if inside else f"{sw.covered / 3**r:.5f}")
            print(f"x0={x0} r={r} | i=2,4,6,8,10,12: " + " ".join(cells), flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("what", choices=["main", "split", "minprice", "upper", "controls"])
    ap.add_argument("--imax", type=int, default=20)
    ap.add_argument("--imin", type=int, default=1)
    ap.add_argument("--i", type=int, nargs="+", default=[5])
    ap.add_argument("--r", type=int, nargs="+", default=[8, 12, 16])
    ap.add_argument("--ymax", type=int, default=100001)
    ap.add_argument("--top", type=int, default=12)
    a = ap.parse_args()
    t = time.time()
    if a.what == "main":
        main_table(a.imax, a.r, a.imin)
    elif a.what == "split":
        for i in a.i:
            split_table(i, a.r[0], a.top)
    elif a.what == "minprice":
        min_price(a.imax, a.ymax)
    elif a.what == "upper":
        upper_table(a.i, a.r[0], a.ymax)
    elif a.what == "controls":
        controls(a.r)
    print(f"[{time.time() - t:.1f}s]", file=sys.stderr)
