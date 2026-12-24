"""Exact-integer checks for the exit-form note (think-d173d0f0de2d). Stdlib only.

Signed shortcut map T(x) = x/2 (x even), (3x+1)/2 (x odd), on all integers.
Exit form of an offset u at clock b: (t, v) = (number of odd steps in the first b steps, T^b u).

  C1  form identity  T^b(2^b w + u) = 3^t w + v           (random w, u, b)
  C1b even-time identity  u + 1 = -sum_i 2^(p_i) 3^-(p_i - i + 1)  (mod 2^b)
  C2  basin of -1 counted by even steps: A(e), ratio A(e+1)/A(e)
  C3  entry times into the four known cycles for |u| <= U0
  C4  offsets vs distinct exit forms and the weight W_h
  C5  fewest even steps e*(n, b) over non-basin |u| <= 2^n, against the run bound
  C6  reload quality: v2(3^r m + 1) - 1 - log2|m|
  C7  control world 5x+1: fewest even steps
  NEG broken variants that must fail

Run: python3 -I checks.py [--u0-bits 20]
"""

from __future__ import annotations

import math
import random
import sys
from collections import Counter

A_LOG = math.log2(3.0)
P_LAYER = (1 - (A_LOG - 1) / 4) / A_LOG
R_S = (1 - P_LAYER) / P_LAYER  # limit of r_s in n-134ebe6494, 0.856451...

CYCLES: list[list[int]] = [
    [-1],
    [1, 2],
    [-5, -7, -10],
    [-17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34],
]
CYCLE_PTS: set[int] = {x for c in CYCLES for x in c}


def T(x: int) -> int:
    return (3 * x + 1) >> 1 if x & 1 else x >> 1


def exit_form(u: int, b: int) -> tuple[int, int]:
    t = 0
    x = u
    for _ in range(b):
        if x & 1:
            t += 1
        x = T(x)
    return t, x


def c1(trials: int = 20000) -> None:
    rng = random.Random(184)
    for _ in range(trials):
        b = rng.randrange(0, 120)
        u = rng.randrange(-(10**9), 10**9)
        w = rng.randrange(-(10**30), 10**30)
        t, v = exit_form(u, b)
        z = (1 << b) * w + u
        for _ in range(b):
            z = T(z)
        assert z == 3**t * w + v, (b, u, w)
    print(
        f"C1  form identity T^b(2^b w+u) = 3^t w + v: {trials} random triples, all exact"
    )


def c1b(umax: int = 3000, b: int = 160) -> None:
    mod = 1 << b
    inv3 = pow(3, -1, mod)
    n = 0
    for u in range(-umax, umax + 1):
        x = u
        ps: list[int] = []
        for j in range(b):
            if not x & 1:
                ps.append(j)
            x = T(x)
        s = 0
        for i, p in enumerate(ps, start=1):
            s += (1 << p) * pow(inv3, p - i + 1, mod)
        assert (u + 1 + s) % mod == 0, u
        n += 1
    print(f"C1b even-time identity mod 2^{b}: {n} offsets |u| <= {umax}, all exact")


def c2(emax: int = 30) -> list[int]:
    """A(e) = number of integers whose orbit reaches -1 after exactly e even steps (e >= 1).

    In y = x + 1: odd step y -> 3y/2, even step y -> (y+1)/2; target y = 0.
    Backward: even-back y -> 2y - 1 (always), odd-back y -> 2y/3 (when 3 | y, y != 0)."""
    level = [-1]  # primary nodes: reached by an even-back step; e = 1
    counts: list[int] = []
    for _e in range(1, emax + 1):
        nodes = 0
        nxt: list[int] = []
        for z in level:
            y = z
            while True:
                nodes += 1
                nxt.append(2 * y - 1)
                if y % 3:
                    break
                y = 2 * y // 3
        counts.append(nodes)
        level = nxt
        if len(level) > 6_000_000:
            break
    return counts


def entry_tables(u0: int) -> tuple[dict[int, tuple[int, int]], int]:
    """sigma(u) = first clock at which the orbit is on a known cycle, tau(u) = odd steps before that.

    Returns the table for 0 < |u| <= u0 and the number of offsets with no entry found (must be 0)."""
    tab: dict[int, tuple[int, int]] = {x: (0, 0) for x in CYCLE_PTS}
    bad = 0
    for mag in range(1, u0 + 1):
        for u in (mag, -mag):
            if u in tab:
                continue
            x = u
            steps = odds = 0
            while True:
                if x & 1:
                    odds += 1
                x = T(x)
                steps += 1
                hit = tab.get(x)
                if hit is not None:
                    tab[u] = (steps + hit[0], odds + hit[1])
                    break
                if steps > 100000:
                    bad += 1
                    break
    return tab, bad


def c3(u0_bits: int) -> dict[int, tuple[int, int]]:
    u0 = 1 << u0_bits
    tab, bad = entry_tables(u0)
    print(
        f"C3  entry into the four known cycles, 0 < |u| <= 2^{u0_bits}: offsets without entry = {bad}"
    )
    print(
        "    bits  max sigma (pos)  argmax   max sigma (neg)  argmax   max sigma/bits"
    )
    for k in range(8, u0_bits + 1, 2):
        lim = 1 << k
        bp = max(range(1, lim + 1), key=lambda u: tab[u][0])
        bn = max(range(1, lim + 1), key=lambda u: tab[-u][0])
        sp, sn = tab[bp][0], tab[-bn][0]
        print(
            f"    {k:4d}  {sp:15d}  {bp:7d}  {sn:15d}  {-bn:7d}  {max(sp, sn) / k:8.2f}"
        )
    return tab


def _entry_point(u: int, sg: int) -> int:
    x = u
    for _ in range(sg):
        x = T(x)
    return x


def c4(tab: dict[int, tuple[int, int]], bits_list: list[int]) -> None:
    print(
        "C4  offsets vs exit forms (transient part, v not on a cycle), weight at r = %.6f"
        % R_S
    )
    print(
        "    bits   offsets   pairs(b,u)  forms(t,v)  max t   h = 2*max sigma   W_pairs        W_forms       post-forms W_post  16h r^(h/6+5)"
    )
    for k in bits_list:
        lim = 1 << k
        pairs = 0
        forms: set[tuple[int, int]] = set()
        tcount: Counter[int] = Counter()
        smax = 0
        for mag in range(1, lim + 1):
            for u in (mag, -mag):
                sg = tab[u][0]
                smax = max(smax, sg)
                x = u
                t = 0
                for _b in range(sg):
                    # form at clock _b is (t, x); x is not yet on a cycle
                    pairs += 1
                    tcount[t] += 1
                    forms.add((t, x))
                    if x & 1:
                        t += 1
                    x = T(x)
        h = 2 * smax
        # post-entry forms (t, cycle point) for clocks sigma <= b <= h - 19, v != -1
        triples = {
            (tab[u][0], tab[u][1], _entry_point(u, tab[u][0]))
            for mag in range(1, lim + 1)
            for u in (mag, -mag)
        }
        post_forms: set[tuple[int, int]] = set()
        for sg, tau, c0 in triples:
            if c0 == -1:
                continue
            x, t = c0, tau
            for _b in range(sg, h - 18):
                post_forms.add((t, x))
                if x & 1:
                    t += 1
                x = T(x)
        w_post = sum(R_S ** (h - 3 - t) for t, _ in post_forms)
        w_pairs = sum(c * R_S ** (h - 3 - t) for t, c in tcount.items())
        fcount: Counter[int] = Counter(t for t, _ in forms)
        w_forms = sum(c * R_S ** (h - 3 - t) for t, c in fcount.items())
        post = 16 * h * R_S ** (h / 6 + 5)
        print(
            f"    {k:4d}  {2 * lim:8d}  {pairs:11d}  {len(forms):10d}  {max(fcount):5d}  {h:15d}   {w_pairs:.3e}    {w_forms:.3e}    {len(post_forms):6d} {w_post:.3e}  {post:.3e}"
        )


def evens_min(n_bits: int, b: int) -> tuple[int, int]:
    """Fewest even steps in the first b steps over |u| <= 2^n whose orbit avoids -1 through clock b."""
    best = (b + 1, 0)
    lim = 1 << n_bits
    for mag in range(0, lim + 1):
        for u in (mag, -mag):
            x = u
            e = 0
            ok = True
            for _ in range(b):
                if x == -1:
                    ok = False
                    break
                if not x & 1:
                    e += 1
                    if e >= best[0]:
                        break
                x = T(x)
            if ok and x != -1 and e < best[0]:
                best = (e, u)
    return best


def c5() -> None:
    print(
        "C5  fewest even steps e*(n,b) over |u| <= 2^n avoiding -1 through b; run bound = least e with"
    )
    print("    b <= (1+log2(2^n+2)) (a^(e+1)-1)/(a-1)")
    print("    n     b   e*   argmin   run-bound e   e*/b")
    for n_bits in (6, 10, 14):
        for b in (50, 100, 200, 400):
            e, u = evens_min(n_bits, b)
            ell = 1 + math.log2((1 << n_bits) + 2)
            eb = 0
            while ell * (A_LOG ** (eb + 1) - 1) / (A_LOG - 1) < b:
                eb += 1
            print(f"    {n_bits:2d}  {b:4d}  {e:3d}  {u:7d}  {eb:11d}   {e / b:.3f}")


def c6(rmax: int = 400, mbits: int = 12) -> None:
    """Reload quality: next run length r' = v2(3^r m + 1) - 1 against the bits of the odd part m."""
    worst: list[tuple[float, int, int, int]] = []
    top = (-99.0, 0, 0, 0)
    ratio_top = (-99.0, 0, 0, 0)
    pw = 1
    for r in range(0, rmax + 1):
        for m in range(-(1 << mbits) + 1, 1 << mbits, 2):
            val = pw * m + 1
            if val == 0:
                continue
            v2 = (val & -val).bit_length() - 1
            rp = v2 - 1
            exc = rp - math.log2(abs(m))
            if exc > top[0]:
                top = (exc, r, m, rp)
            if r >= 20:
                q = (rp - math.log2(abs(m))) / r
                if q > ratio_top[0]:
                    ratio_top = (q, r, m, rp)
        pw *= 3
    worst.append(top)
    print(f"C6  reload quality over 0 <= r <= {rmax}, odd |m| < 2^{mbits}:")
    print(
        f"    max of r' - log2|m| = {top[0]:.2f} at r = {top[1]}, m = {top[2]} (r' = {top[3]}); log2(#pairs) = {math.log2((rmax + 1) * (1 << mbits)):.2f}"
    )
    print(
        f"    max of (r' - log2|m|)/r over r >= 20 = {ratio_top[0]:.3f} at r = {ratio_top[1]}, m = {ratio_top[2]} (r' = {ratio_top[3]}); geometric reload needs about a-1 = {A_LOG - 1:.3f}"
    )


def c7() -> None:
    """Control world 5x+1 (shortcut (5x+1)/2): no integer fixed point of the odd branch, divergence expected."""

    def t5(x: int) -> int:
        return (5 * x + 1) >> 1 if x & 1 else x >> 1

    print("C7  control 5x+1: fewest even steps over 0 < |u| <= 2^10")
    for b in (100, 200, 400):
        best = (b + 1, 0)
        for mag in range(1, 1025):
            for u in (mag, -mag):
                x = u
                e = 0
                for _ in range(b):
                    if not x & 1:
                        e += 1
                    x = t5(x)
                if e < best[0]:
                    best = (e, u)
        print(
            f"    b = {b:4d}: e* = {best[0]:4d} at u = {best[1]:6d}  (e*/b = {best[0] / b:.3f})"
        )


def neg() -> None:
    # (a) forms need t: same v at different t gives different X.
    t1, v1 = exit_form(-3, 3)  # -3 -> -4 -> -2 -> -1
    t2, v2 = exit_form(-1, 3)
    assert v1 == v2 == -1 and t1 != t2
    w = 12345
    assert 3**t1 * w + v1 != 3**t2 * w + v2
    print(
        f"NEG (a) dropping t from the form fails: u=-3 and u=-1 at b=3 both exit at v=-1 with t={t1} vs t={t2}"
    )
    # (b) mutated identity 3^(t+1) must fail.
    t, v = exit_form(7, 5)
    z = (1 << 5) * w + 7
    for _ in range(5):
        z = T(z)
    assert z == 3**t * w + v and z != 3 ** (t + 1) * w + v
    print("NEG (b) mutated constant 3^(t+1) w + v rejected at (b,u,w) = (5,7,12345)")
    # (c) the run bound is violated if the -1 exclusion is dropped.
    b = 200
    ell = 1 + math.log2(3)
    assert b > ell * (A_LOG ** (0 + 1) - 1) / (A_LOG - 1)
    print(
        "NEG (c) dropping 'no state equals -1': u=-1 has e=0 at b=200, run bound gives b <= %.2f: rejected"
        % (ell,)
    )


def main() -> None:
    u0_bits = 20
    if "--u0-bits" in sys.argv:
        u0_bits = int(sys.argv[sys.argv.index("--u0-bits") + 1])
    print(f"a = {A_LOG:.6f}, p = {P_LAYER:.7f}, r = {R_S:.6f}, 1/r = {1 / R_S:.6f}")
    c1()
    c1b()
    counts = c2()
    print("C2  basin of -1 by even steps: A(e), e = 1..%d" % len(counts))
    print("    " + " ".join(str(c) for c in counts[:16]) + " ...")
    ratios = [
        counts[i + 1] / counts[i] for i in range(len(counts) - 6, len(counts) - 1)
    ]
    print(
        "    last ratios A(e+1)/A(e): "
        + " ".join(f"{x:.4f}" for x in ratios)
        + f"; r*ratio = {R_S * ratios[-1]:.4f} (>1: per-offset union diverges)"
    )
    tab = c3(u0_bits)
    c4(tab, [k for k in (10, 14, 18) if k <= u0_bits])
    c5()
    c6()
    c7()
    neg()


if __name__ == "__main__":
    main()
