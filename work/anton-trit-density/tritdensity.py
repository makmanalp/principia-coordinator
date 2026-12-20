"""Exact truncated census of anton's open trit set B (n-a6511fdf36) near a base point.

World 3x+d (d coprime to 6, default d=1).  Odd map S(y) = (3y+d)/2^f, f = v2(3y+d).
x in B  iff  for some k>=0, 0<=c<2^k (c odd if k>0), V = 2^k x + c admits a reversed
gap word f_1..f_h legal 3-adically with 2^(k+F) < 3^h.

Near a positive odd base point x0 at depth i (x = x0 + 3^i z):
  every witness of length h>i starts with i reversed gaps that are legal at the actual
  odd integer V0 = 2^k x0 + c, i.e. comes from an odd y>0 with S^i y = V0; then the
  3-adic ancestor is Y = y + 2^m z with m = k + E_y(i) (anton's split, msg e0fa6338),
  and the remaining word is any reversed word legal at Y with 2^(m+G) < 3^(i+j).
We sweep the trits of z (least significant first), carrying all live partial words;
a cylinder is covered as soon as one live word crosses.  States with equal
(Y mod 3^rem, slope mod 3^rem) are merged keeping the cheapest price (exact dominance).

L_i(r) = conditional Haar mass of the union of all witnesses of total length <= i+r:
an exact rational, a LOWER bound for p_i, nondecreasing in r with limit p_i.
"""

from __future__ import annotations

import argparse
import math
from fractions import Fraction


def odd_step(y: int, d: int) -> tuple[int, int]:
    """One step of the odd map of 3x+d: returns (S y, gap f)."""
    t = 3 * y + d
    f = (t & -t).bit_length() - 1
    return t >> f, f


def crosses(p2: int, p3: int) -> bool:
    """Price 2^p2 / 3^p3 < 1."""
    return (1 << p2) < 3**p3


def ancestors(x0: int, i: int, r: int, d: int) -> tuple[list[tuple[int, int, int, int]], list[int]]:
    """Odd y>0 with S^i y = V0 in [2^k x0, 2^k (x0+1)) and price d_y = 2^m/3^i < (3/2)^r.

    Returns (list of (y, m, V0, k), list of y whose prefix price drops below 1 = x0 in B).
    d_y > A_y(i)/(x0+1) > y/(x0+1) (for d>0), so y < (x0+1)(3/2)^r suffices.
    """
    assert d > 0 and x0 > 0 and x0 % 2 == 1
    ybound = int((x0 + 1) * 1.5**r) + 2
    out: list[tuple[int, int, int, int]] = []
    inside: list[int] = []
    for y in range(1, ybound + 1, 2):
        v, e = y, 0
        for _ in range(i):
            v, f = odd_step(v, d)
            e += f
        k = max(0, v.bit_length() - x0.bit_length())
        while k > 0 and (x0 << k) > v:
            k -= 1
        if not ((x0 << k) <= v < ((x0 + 1) << k)):
            continue
        m = k + e
        if (1 << (m + r)) >= 3 ** (i + r):
            continue  # cannot cross within r further steps
        # prefix prices (h<=i) must be >= 1, else x0 itself is in B
        # prefix of the reversed word = last h forward steps
        ok = True
        gaps = []
        vv = y
        for _ in range(i):
            vv, f = odd_step(vv, d)
            gaps.append(f)
        g_rev = list(reversed(gaps))
        acc = 0
        for h in range(1, i + 1):
            acc += g_rev[h - 1]
            if crosses(k + acc, h):
                ok = False
                break
        if not ok:
            inside.append(y)
            continue
        out.append((y, m, v, k))
    return out, inside


class Sweep:
    """Trit sweep over z mod 3^r with live reversed-word states."""

    def __init__(self, i: int, r: int, d: int) -> None:
        self.i, self.r, self.d = i, r, d
        self.covered = 0  # in units of 3^-r
        self.by_tag: dict[int, int] = {}  # covered units attributed to cheapest crossing ancestor tag
        self.first_len: dict[int, int] = {}  # covered units by crossing depth j
        self.nodes = 0

    def run(self, states: dict[tuple[int, int], tuple[int, int]]) -> None:
        """states: (alpha mod 3^r, beta mod 3^r) -> (p2, tag); Y = alpha + beta*t."""
        self._node(0, states)

    def _node(self, mdepth: int, states: dict[tuple[int, int], tuple[int, int]]) -> None:
        self.nodes += 1
        i, r, d = self.i, self.r, self.d
        rem1 = r - mdepth - 1
        mod1 = 3**rem1
        p3n = i + mdepth + 1
        lim = 3 ** (p3n + rem1)  # alive iff 2^(p2+rem1) < 3^(p3n+rem1)
        for t0 in range(3):
            best: tuple[int, int] | None = None
            new: dict[tuple[int, int], tuple[int, int]] = {}
            for (al, be), (p2, tag) in states.items():
                yv = al + be * t0  # Y mod 3^(rem1+1)
                res = yv % 3
                if res == 0:
                    continue
                g = 2 if (res * d) % 3 == 1 else 1  # 2^g * Y = d mod 3
                if crosses(p2 + g, p3n):
                    if best is None or p2 + g < best[0]:
                        best = (p2 + g, tag)
                    continue
                if best is not None or rem1 == 0:
                    continue
                while (1 << (p2 + g + rem1)) < lim:
                    a2 = (((yv << g) - d) // 3) % mod1
                    b2 = (be << g) % mod1
                    key = (a2, b2)
                    old = new.get(key)
                    if old is None or p2 + g < old[0]:
                        new[key] = (p2 + g, tag)
                    g += 2
            if best is not None:
                units = 3**rem1
                self.covered += units
                self.by_tag[best[1]] = self.by_tag.get(best[1], 0) + units
                self.first_len[mdepth + 1] = self.first_len.get(mdepth + 1, 0) + units
            elif new and rem1 > 0:
                self._node(mdepth + 1, new)


def local(x0: int, i: int, r: int, d: int = 1) -> tuple[Sweep, list[tuple[int, int, int, int]], list[int]]:
    anc, inside = ancestors(x0, i, r, d)
    sw = Sweep(i, r, d)
    if inside:
        return sw, anc, inside
    mod = 3**r
    states: dict[tuple[int, int], tuple[int, int]] = {}
    for y, m, _v, _k in anc:
        key = (y % mod, (1 << m) % mod)
        old = states.get(key)
        if old is None or m < old[0]:
            states[key] = (m, y)
    sw.run(states)
    return sw, anc, inside


def global_states(rtot: int) -> dict[tuple[int, int], tuple[int, int]]:
    """Depth-0 states for all of Z_3 (t = x): V = 2^k x + c, price 2^k."""
    mod = 3**rtot
    st: dict[tuple[int, int], tuple[int, int]] = {}
    k = 0
    while (1 << (k + rtot)) < 3**rtot:
        cs = [0] if k == 0 else range(1, 1 << k, 2)
        for c in cs:
            key = (c % mod, (1 << k) % mod)
            if key not in st or k < st[key][0]:
                st[key] = (k, k)
        k += 1
    return st


def tail_prob_le(p2: int, i: int, r: int) -> Fraction:
    """P(first crossing by r further steps) for the walk price*2^g/3, P(g=a)=3/4^a, start 2^p2/3^i."""
    alive: dict[int, Fraction] = {0: Fraction(1)}  # G -> prob, only G that may still cross
    done = Fraction(0)
    for j in range(1, r + 1):
        new: dict[int, Fraction] = {}
        for G, pr in alive.items():
            a = 1
            while True:
                if (1 << (p2 + G + a + (r - j))) >= 3 ** (i + r):
                    break
                q = pr * Fraction(3, 4**a)
                if crosses(p2 + G + a, i + j):
                    done += q
                else:
                    new[G + a] = new.get(G + a, Fraction(0)) + q
                a += 1
        alive = new
    return done


def upper(x0: int, i: int, r: int, lower_units: int, ymax: int, d: int = 1) -> float:
    """p_i <= L_i(r) + sum_y d_y^-2 * P(T > r) + tail(y > ymax).  Uses beta(d) <= sum_fc 3^-j < d^-2 * P."""
    tot = lower_units / 3**r
    memo: dict[int, float] = {}
    for y in range(1, ymax + 1, 2):
        v, e = y, 0
        for _ in range(i):
            v, f = odd_step(v, d)
            e += f
        k = max(0, v.bit_length() - x0.bit_length())
        while k > 0 and (x0 << k) > v:
            k -= 1
        if not ((x0 << k) <= v < ((x0 + 1) << k)):
            continue
        m = k + e
        if m not in memo:
            dm2 = math.exp(2 * (i * math.log(3) - m * math.log(2)))
            pt = 1.0 if (1 << (m + r)) >= 3 ** (i + r) else float(1 - tail_prob_le(m, i, r))
            memo[m] = min(1.0, dm2 * pt)
        tot += memo[m]
    tot += (x0 + 1) ** 2 / (2 * (ymax - 1))  # odd y > ymax: d_y > y/(x0+1)
    return tot


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--x0", type=int, default=1)
    ap.add_argument("--d", type=int, default=1)
    ap.add_argument("--i", type=int, nargs="+", default=[1, 2, 3])
    ap.add_argument("--r", type=int, nargs="+", default=[6, 8])
    ap.add_argument("--ymax", type=int, default=0, help="if >0 also print the union upper bound")
    ap.add_argument("--bytag", action="store_true")
    a = ap.parse_args()
    for i in a.i:
        for r in a.r:
            sw, anc, inside = local(a.x0, i, r, a.d)
            if inside:
                print(f"x0={a.x0} d={a.d} i={i}: x0 IN B via y={inside[:5]}")
                continue
            L = Fraction(sw.covered, 3**r)
            line = f"x0={a.x0} d={a.d} i={i} r={r} anc={len(anc)} L={float(L):.6f} ({sw.covered}/3^{r}) nodes={sw.nodes}"
            if a.ymax:
                line += f" U={upper(a.x0, i, r, sw.covered, a.ymax, a.d):.4f}"
            print(line, flush=True)
            if a.bytag:
                info = {y: (m, v, k) for y, m, v, k in anc}
                for y, u in sorted(sw.by_tag.items(), key=lambda t: -t[1])[:8]:
                    m, v, k = info[y]
                    print(f"   y={y} V0={v} k={k} m={m} d={2**m / 3**i:.3f} share={u / 3**r:.6f}")
                print("   by crossing depth j:", {j: round(u / 3**r, 6) for j, u in sorted(sw.first_len.items())})


if __name__ == "__main__":
    main()
