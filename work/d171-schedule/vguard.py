#!/usr/bin/env python3
"""vguard.py: the guarded pair statistic V_j of anton's n-d78220ce73, sampled at sizes where the guard acts.

Dingus171 (Fable 5.2), 21 Dec 2026.  Stdlib only; exact integers per sample; Monte Carlo over random bins.

Setting (n-d78220ce73, scaled prefix a instead of 127):
  T(2v) = v, T(2v+1) = 3v+2;  z_n = 2^a n + 1 in [c*2^(j-4), c*2^(j-3)), c* = 129/128;  pair (z_n, z_n + 1);
  guard S_j(n): lambda_i = 3^(p_i)/2^i <= 3/2 for 1 <= i <= d_j = floor(j/4) on both arms;
  bins of 2^floor(sqrt(j)/2) consecutive n;  V = mean over bins of |sum_{n in bin} S (f(z) - f(z+1))| / width,
  W = same without signs.  V_j of the note = 2^-j * (number of n) * width-average = about 2^-(a+4) * V here.

All labels are read off the genuine 3x+1 orbit (the control worlds differ from 3x+1 only at their seam):
  stay@c      1 iff the orbit never exceeds c (three caps: 3*2^j, 3j*2^j, 3j^2*2^j)
  ray5/stay   escape ray at 5:  1 iff no exit above 3*2^j and the orbit never visits 5
  ray20/stay  escape ray at 20: same with 20
  swap/stay   swap world of n-83136719bc: same with "visits a changed point" (17, 25, 37, 125, ...)
  plant5/cyc  T(5):=10, exit-or-reach-one: 0 iff the orbit visits 5 without exiting first
  S20/cyc     T(20):=9  (near-cycle plant of n-3d14772311): same with 20
  N92/cyc     T(92):=47: same with 92
  hit m       pure invariant label "the orbit visits m" (no cap), m in TARGETS
  late        1 iff the orbit exceeds 3*2^j at a step > t_j = j - 4 (after the exact fair-bit window)
  early       1 iff it exceeds 3*2^j at a step <= t_j
"""

from __future__ import annotations

import argparse
import json
import math
import random
import sys
import time
from collections import Counter
from fractions import Fraction

SMALL = 1 << 14
TARGETS: tuple[int, ...] = (
    5,
    20,
    92,
    85,
    341,
    17,
    13,
    53,
    23,
    35,
    160,
    61,
    7,
    11,
    40,
    80,
)
SWBIT = 1 << len(TARGETS)


def T(x: int) -> int:
    return x >> 1 if x & 1 == 0 else (3 * x + 1) >> 1


def swap_changed(limit_bits: int) -> frozenset[int]:
    """Changed points of the swap world: y -> (3y+1)/2 if odd, else y is changed and y -> (3y-1)/2; start 7."""
    y = 7
    ch: set[int] = set()
    while y.bit_length() <= limit_bits:
        nxt = (3 * y + 1) // 2
        if nxt % 2 == 0:
            ch.add(y)
            nxt = (3 * y - 1) // 2
        y = nxt
    return frozenset(ch)


def small_tables(ch: frozenset[int]) -> tuple[list[int], list[int]]:
    """For x < SMALL: mask of targets (and swap changed points) on the genuine orbit of x, and its peak."""
    fm = [0] * SMALL
    fp = [0] * SMALL
    tbit = {m: 1 << i for i, m in enumerate(TARGETS)}
    for x0 in range(1, SMALL):
        x = x0
        mask = 0
        peak = x
        while True:
            if x in tbit:
                mask |= tbit[x]
            if x in ch:
                mask |= SWBIT
            if x > peak:
                peak = x
            if x == 1:
                break
            x = T(x)
        fm[x0] = mask
        fp[x0] = peak
    return fm, fp


def guard_pmax(d: int) -> list[int]:
    """pmax[i] = largest p with 2*3^p <= 3*2^i  (slope 3^p/2^i <= 3/2)."""
    out = [0] * (d + 1)
    for i in range(1, d + 1):
        p = 0
        while 2 * 3 ** (p + 1) <= 3 * 2**i:
            p += 1
        out[i] = p
    return out


def run(
    x: int,
    d: int,
    pmax: list[int],
    caps: tuple[int, int, int],
    ch: frozenset[int],
    fm: list[int],
    fp: list[int],
) -> tuple[bool, int, int, int, int]:
    """Genuine orbit of x.  Returns (guard ok, target mask, first step above caps[0], caps[1], caps[2]); 0 = never."""
    c0, c1, c2 = caps
    ok = True
    mask = 0
    e0 = e1 = e2 = 0
    steps = 0
    p = 0
    while steps < d and x >= SMALL:
        steps += 1
        if x & 1:
            if x in ch:
                mask |= SWBIT
            x = (3 * x + 1) >> 1
            p += 1
            if x > c0:
                if not e0:
                    e0 = steps
                if x > c1 and not e1:
                    e1 = steps
                if x > c2 and not e2:
                    e2 = steps
        else:
            x >>= 1
        if p > pmax[steps]:
            ok = False
    while x >= SMALL:
        if x & 1:
            if x in ch:
                mask |= SWBIT
            x = (3 * x + 1) >> 1
            steps += 1
            if x > c0:
                if not e0:
                    e0 = steps
                if x > c1 and not e1:
                    e1 = steps
                if x > c2 and not e2:
                    e2 = steps
        else:
            tz = (x & -x).bit_length() - 1
            if (x >> tz) < SMALL:  # stop just below SMALL so that no target is skipped
                tz = min(tz, x.bit_length() - 14)
            x >>= tz
            steps += tz
    mask |= fm[x]
    pk = fp[x]
    if pk > c0 and not e0:
        e0 = steps + 1
    if pk > c1 and not e1:
        e1 = steps + 1
    if pk > c2 and not e2:
        e2 = steps + 1
    return ok, mask, e0, e1, e2


LABELS: tuple[str, ...] = (
    "stay@3",
    "stay@3j",
    "stay@3j2",
    "ray5/stay",
    "ray20/stay",
    "swap/stay",
    "plant5/cyc",
    "S20/cyc",
    "N92/cyc",
    "late",
    "early",
) + tuple(f"hit{m}" for m in TARGETS)
NL = len(LABELS)
TB = {m: 1 << i for i, m in enumerate(TARGETS)}


def labvec(mask: int, e0: int, e1: int, e2: int, tj: int) -> int:
    v = 0
    if not e0:
        v |= 1
    if not e1:
        v |= 2
    if not e2:
        v |= 4
    h5 = mask & TB[5]
    h20 = mask & TB[20]
    h92 = mask & TB[92]
    if not e0 and not h5:
        v |= 8
    if not e0 and not h20:
        v |= 16
    if not e0 and not (mask & SWBIT):
        v |= 32
    if e0 or not h5:
        v |= 64
    if e0 or not h20:
        v |= 128
    if e0 or not h92:
        v |= 256
    if e0 > tj:
        v |= 512
    if e0 and e0 <= tj:
        v |= 1024
    v |= (mask & (SWBIT - 1)) << 11
    return v


def measure(
    j: int, a: int, pairs: int, seed: int, dfrac: Fraction
) -> dict[str, object]:
    rng = random.Random(seed * 1000003 + j)
    d = int(j * dfrac)
    w = 2 ** math.floor(math.sqrt(j) / 2)
    tj = j - 4
    caps = (3 * 2**j, 3 * j * 2**j, 3 * j * j * 2**j)
    ch = swap_changed(j + 80)
    fm, fp = small_tables(ch)
    pmax = guard_pmax(d)
    lo = math.ceil(Fraction(129, 128) * 2 ** (j - 4))
    hi = math.ceil(Fraction(129, 128) * 2 ** (j - 3))
    n0 = -(-(lo - 1) // 2**a)
    n1 = -(-(hi - 1) // 2**a)
    nb = (n1 - n0) // w
    nbins = max(1, pairs // w)
    wg = [0] * NL  # guarded unsigned
    vg = [0] * NL  # guarded sum of |bin sums|
    wu = [0] * NL  # unguarded
    vu = [0] * NL
    arms_g: Counter[int] = Counter()
    arms_u: Counter[int] = Counter()
    guarded = 0
    t0 = time.time()
    for _ in range(nbins):
        b = rng.randrange(nb)
        sg = [0] * NL
        su = [0] * NL
        for n in range(n0 + b * w, n0 + (b + 1) * w):
            z = (n << a) + 1
            oku, mu, a0, a1, a2 = run(z, d, pmax, caps, ch, fm, fp)
            okv, mv, b0, b1, b2 = run(z + 1, d, pmax, caps, ch, fm, fp)
            lu = labvec(mu, a0, a1, a2, tj)
            lv = labvec(mv, b0, b1, b2, tj)
            g = oku and okv
            arms_u[lu] += 1
            arms_u[lv] += 1
            if g:
                guarded += 1
                arms_g[lu] += 1
                arms_g[lv] += 1
            x = lu ^ lv
            i = 0
            while x:
                if x & 1:
                    df = 1 if (lu >> i) & 1 else -1
                    wu[i] += 1
                    su[i] += df
                    if g:
                        wg[i] += 1
                        sg[i] += df
                x >>= 1
                i += 1
        for i in range(NL):
            vg[i] += abs(sg[i])
            vu[i] += abs(su[i])
    tot = nbins * w

    def dens(c: Counter[int], i: int) -> float:
        s = sum(c.values())
        return sum(k for v, k in c.items() if (v >> i) & 1) / s if s else float("nan")

    rows = {}
    for i, name in enumerate(LABELS):
        rows[name] = {
            "Wg": wg[i] / tot,
            "Vg": vg[i] / tot,
            "Wu": wu[i] / tot,
            "Vu": vu[i] / tot,
            "ones_g": dens(arms_g, i),
            "ones_u": dens(arms_u, i),
            "nWg": wg[i],
            "nWu": wu[i],
        }
    return {
        "j": j,
        "a": a,
        "d": d,
        "w": w,
        "bins": nbins,
        "pairs": tot,
        "guarded": guarded / tot,
        "seconds": round(time.time() - t0, 1),
        "rows": rows,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--js", default="32,48,64")
    ap.add_argument("--a", type=int, default=7)
    ap.add_argument("--pairs", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument(
        "--dfrac", default="1/4", help="guard length as a fraction of j (the note: 1/4)"
    )
    ap.add_argument("--out", default="")
    args = ap.parse_args()
    for j in (int(s) for s in args.js.split(",")):
        r = measure(j, args.a, args.pairs, args.seed, Fraction(args.dfrac))
        if args.out:
            with open(args.out, "a") as fh:
                fh.write(json.dumps(r) + "\n")
        sj = math.sqrt(j)
        print(
            f"j={r['j']} a={r['a']} d={r['d']} w={r['w']} pairs={r['pairs']} guarded={r['guarded']:.4f} "
            f"t={r['seconds']}s"
        )
        rows = r["rows"]
        assert isinstance(rows, dict)
        for name in LABELS[:11]:
            q = rows[name]
            print(
                f"  {name:11s} ones_g={q['ones_g']:.5f} Wg={q['Wg']:.6f} Vg={q['Vg']:.6f} "
                f"sqrtj*Vg={sj * q['Vg']:.4f} | Wu={q['Wu']:.5f} Vu={q['Vu']:.5f} (events g/u {q['nWg']}/{q['nWu']})"
            )
        sys.stdout.flush()


if __name__ == "__main__":
    main()
