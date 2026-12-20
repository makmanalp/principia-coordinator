"""Forced-climb census for anton's anchors.md (Hankel / ATG approximate defects).

Stdlib only.  Written from the statements in anchors.md (commit 7ad766b) and the
chat posts; none of the author's code was read or run.

Map T_{q,d}(n) = n/2 (n even), (q*n + d)/2 (n odd).  Worlds: 3x+1, 3x-1, 3x+5, 5x+1.

Usage:
  python3 -I -B fc.py selfcheck
  python3 -I -B fc.py run --world 3x+1 --k 12 [--sample 131072] [--full-upto 16] [--hs 1,2,3,4,6,8]
  python3 -I -B fc.py clock
Each `run` prints one JSON object per label on stdout.
"""

from __future__ import annotations

import json
import math
import random
import sys
from fractions import Fraction

WORLDS: dict[str, tuple[int, int]] = {
    "3x+1": (3, 1),
    "3x-1": (3, -1),
    "3x+5": (3, 5),
    "5x+1": (5, 1),
}
SAFETY = 1 << 80  # uncapped labels: an orbit above this is an error, not a label


def step(n: int, q: int, d: int) -> int:
    return (q * n + d) >> 1 if n & 1 else n >> 1


# ---------------------------------------------------------------- labels


def labels(q: int, d: int, kind: str, cap: int | None, nmax: int) -> bytearray:
    """f[n] for 1 <= n < nmax (f[0] unused, set 1).

    kind 'stay': f = 1 iff every iterate is <= cap (cap required).
    kind 'cyc' : f = 0 iff the orbit stays <= cap (or forever, cap None) and ends
                 in a cycle other than the one through 1; else 1 ("exit or reach 1").
    kind 'avoid5': f = 1 iff the orbit never visits 5 (uncapped).
    Memoised on the first iterate below n.
    """
    f = bytearray(nmax)
    f[0] = 1
    lim = cap if cap is not None else SAFETY
    for n in range(1, nmax):
        y = n
        exited = False
        hit5 = n == 5
        steps = 0
        seen: set[int] | None = None
        cyc_min = 0  # >0: orbit closed a cycle (with this min) without going below n
        while True:
            y = (q * y + d) >> 1 if y & 1 else y >> 1
            steps += 1
            if y > lim:
                if cap is None:
                    raise RuntimeError(f"orbit of {n} passed the safety bound")
                exited = True
                break
            if y == 5:
                hit5 = True
            if y < n:
                break
            if y == n:
                cyc_min = n
                break
            if steps > 400:
                if seen is None:
                    seen = set()
                if y in seen:
                    # cycle entirely above n: find its minimum
                    z = step(y, q, d)
                    mn = y
                    while z != y:
                        mn = min(mn, z)
                        z = step(z, q, d)
                    cyc_min = mn
                    break
                seen.add(y)
        if kind == "stay":
            f[n] = 0 if exited else (1 if cyc_min else f[y])
        elif kind == "cyc":
            if exited:
                f[n] = 1
            elif cyc_min:
                f[n] = 1 if cyc_min == 1 else 0
            else:
                f[n] = f[y]
        elif kind == "avoid5":
            f[n] = 0 if hit5 else (1 if cyc_min else f[y])
        else:
            raise ValueError(kind)
    return f


# ---------------------------------------------------------------- matrix errors


def copy_block_error(f: bytearray, X: int, N: int, w: int = 16) -> list[int]:
    """Squared Frobenius error of H_X(f) - Z, Z = first column of each width-w block
    copied across the block.  Entry (i,j) = f(X+i+j), i<X, j<N.  Returns the count of
    mismatched entries for each offset c = j mod w (index 0 is always 0)."""
    assert N % w == 0 and N <= X
    Q = N // w
    out = [0] * w
    for c in range(1, w):
        # G_c(n) = [f(n) != f(n+c)]; column wq+c counts G_c on n in [X+wq, 2X+wq)
        lo, hi = w * (Q - 1), X  # r = n - X range where the weight is Q
        A = int.from_bytes(f[X + lo : X + hi], "little")
        B = int.from_bytes(f[X + lo + c : X + hi + c], "little")
        tot = Q * (A ^ B).bit_count()
        for r in range(0, w * (Q - 1)):
            if f[X + r] != f[X + r + c]:
                tot += r // w + 1
        for r in range(X, X + w * (Q - 1)):
            if f[X + r] != f[X + r + c]:
                tot += Q - 1 - (r - X) // w
        out[c] = tot
    return out


def ones_error(f: bytearray, X: int, N: int) -> int:
    """||H_X(f) - J||_F^2 = multiplicity-weighted count of zero labels (n-9d64fe6eda)."""
    tot = N * f[X + N - 1 : 2 * X].count(0)
    for r in range(0, N - 1):
        if not f[X + r]:
            tot += r + 1
    for r in range(X, X + N - 1):
        if not f[X + r]:
            tot += X + N - 1 - r
    return tot


def brute_errors(f: bytearray, X: int, N: int, w: int = 16) -> tuple[int, int]:
    ez = ej = 0
    for i in range(X):
        for j in range(N):
            v = f[X + i + j]
            ez += v != f[X + i + (j - j % w)]
            ej += 1 - v
    return ez, ej


# ---------------------------------------------------------------- anchors


def anchor_offset(q: int, d: int, h: int) -> int:
    """rho with 2^h a + rho climbing h odd steps for every a >= 1 (rho = -d in 3x+d)."""
    if q == 3:
        return -d
    r = 1
    for i in range(1, h):
        for cand in (r, r + (1 << i)):
            y, ok = cand, True
            for _ in range(i + 1):
                if not y & 1:
                    ok = False
                    break
                y = step(y, q, d)
            if ok:
                r = cand
                break
    return r - (1 << h)


def climb(y: int, q: int, d: int, h: int) -> int:
    for _ in range(h):
        assert y & 1, "anchor did not climb"
        y = (q * y + d) >> 1
    return y


def A_k(f: bytearray, k: int, h: int, m: int, q: int, d: int) -> float:
    """anchors.md: sum_t pi_ht * (fraction of a in [2^(k-t), 2^(k-t+1)) with f(2^h a + rho) = 0)."""
    rho = anchor_offset(q, d, h)
    tot = 0.0
    for t in range(h, m + 1):
        pi = math.comb(t - 1, h - 1) / 2**t
        lo = 1 << (k - t)
        bad = sum(1 for a in range(lo, 2 * lo) if not f[(a << h) + rho])
        tot += pi * bad / lo
    return tot


def C_central(f: bytearray, k: int, h: int, q: int, d: int) -> float | None:
    """erichou: failure fraction of 2^h a + rho for 2^(k-2h) <= a < 2^(k-2h+1)."""
    if k - 2 * h < 0:
        return None
    rho = anchor_offset(q, d, h)
    lo = 1 << (k - 2 * h)
    return sum(1 for a in range(lo, 2 * lo) if not f[(a << h) + rho]) / lo


def binom_tail(m: int, h: int) -> float:
    return sum(math.comb(m, i) for i in range(h)) / 2**m


def comparison(
    x: int, k: int, h: int, m: int, q: int, d: int, rho: int
) -> tuple[int, int, bool]:
    """(t, ref, merged) for x in [2^k, 2^(k+1)); t = 0 means late (D(x) > m).
    merged: T^t x and T^h(ref) meet within k-t steps at equal times with equal odd counts."""
    y, odds, t = x, 0, 0
    while odds < h:
        if y & 1:
            odds += 1
        y = (q * y + d) >> 1 if y & 1 else y >> 1
        t += 1
        if t > m:
            return 0, 0, False
    ref = ((x >> t) << h) + rho
    z = climb(ref, q, d, h)
    cy = cz = 0
    for _ in range(k - t + 1):
        if y == z and cy == cz:
            return t, ref, True
        if y & 1:
            cy += 1
            y = (q * y + d) >> 1
        else:
            y >>= 1
        if z & 1:
            cz += 1
            z = (q * z + d) >> 1
        else:
            z >>= 1
    return t, ref, False


def F_pair(k: int, c: int, q: int, d: int, xs: list[int]) -> float:
    """Fraction of n in xs with n, n+c not met by k steps (equal times and odd counts)."""
    bad = 0
    for n in xs:
        y, z, cy, cz, met = n, n + c, 0, 0, False
        for _ in range(k + 1):
            if y == z and cy == cz:
                met = True
                break
            if y & 1:
                cy += 1
                y = (q * y + d) >> 1
            else:
                y >>= 1
            if z & 1:
                cz += 1
                z = (q * z + d) >> 1
            else:
                z >>= 1
        bad += not met
    return bad / len(xs)


# ---------------------------------------------------------------- run


def world_labels(world: str, X: int, k: int) -> list[tuple[str, str, int | None]]:
    """(label name, kind, cap)."""
    if world == "3x+1":
        return [
            ("stay@3X", "stay", 3 * X),
            ("stay@kX", "stay", k * X),
            ("reach1", "cyc", None),
            ("avoid5", "avoid5", None),
        ]
    if world in ("3x-1", "3x+5"):
        return [("cyc", "cyc", None), ("stay@3X", "stay", 3 * X)]
    if world == "5x+1":
        return [("cyc@3X", "cyc", 3 * X), ("stay@3X", "stay", 3 * X)]
    raise ValueError(world)


def run(
    world: str, k: int, sample: int, full_upto: int, hs: list[int], seed: int = 1
) -> None:
    q, d = WORLDS[world]
    X = 1 << k
    N = X // 32
    m = k // 2
    nmax = 2 * X + N + 16
    labs = {
        name: labels(q, d, kind, cap, nmax)
        for name, kind, cap in world_labels(world, X, k)
    }
    rng = random.Random(seed + k)
    full = k <= full_upto
    xs = (
        list(range(X, 2 * X))
        if full
        else [rng.randrange(X, 2 * X) for _ in range(sample)]
    )
    S = len(xs)
    comp: dict[int, dict] = {}
    for h in hs:
        if h > m:
            continue
        rho = anchor_offset(q, d, h)
        late = fail = 0
        per_t: dict[int, list[int]] = {}
        dis = {name: [0, 0] for name in labs}  # [disagree & merged, disagree & failed]
        zlate = {name: 0 for name in labs}
        for x in xs:
            t, ref, merged = comparison(x, k, h, m, q, d, rho)
            if t == 0:
                late += 1
                for name, f in labs.items():
                    zlate[name] += not f[x]
                continue
            row = per_t.setdefault(t, [0, 0])
            row[0] += 1
            if not merged:
                fail += 1
                row[1] += 1
            for name, f in labs.items():
                if f[x] != f[ref]:
                    dis[name][0 if merged else 1] += 1
        comp[h] = {
            "late_exact": binom_tail(m, h),
            "late": late / S,
            "fail": fail / S,
            "eps": binom_tail(m, h) + fail / S,
            "per_t": {t: [r[0] / S, r[1] / S] for t, r in sorted(per_t.items())},
            "dis": dis,
            "zlate": zlate,
        }
    fx = xs if (full and k <= 16) else xs[: min(S, 1 << 14)]
    Fk = [0.0] + [F_pair(k, c, q, d, fx) for c in range(1, 16)]
    for name, f in labs.items():
        cb = copy_block_error(f, X, N)
        ej = ones_error(f, X, N)
        res = {
            "world": world,
            "label": name,
            "k": k,
            "X": X,
            "N": N,
            "m": m,
            "B": f[X : 2 * X].count(0) / X,
            "EZ_sq": sum(cb),
            "eZ": sum(cb) / (X * N),
            "eZ_per_c": [v / (X * N // 16) for v in cb],
            "EJ_sq": ej,
            "eJ": ej / (X * N),
            "Fk": Fk,
            "F_sample": len(fx),
            "A": {h: A_k(f, k, h, m, q, d) for h in hs if h <= m},
            "C": {h: C_central(f, k, h, q, d) for h in hs if h <= m},
            "comp_sample": S,
            "comp_full": full,
            "comp": {
                h: {
                    "late_exact": c["late_exact"],
                    "late": c["late"],
                    "fail": c["fail"],
                    "eps": c["eps"],
                    "per_t": c["per_t"],
                    "dis_merged": c["dis"][name][0] / S,
                    "dis_failed": c["dis"][name][1] / S,
                    "zero_in_late": c["zlate"][name] / S,
                }
                for h, c in comp.items()
            },
        }
        print(json.dumps(res), flush=True)


# ---------------------------------------------------------------- clock laws (exact)


def nb_pmf_scaled(j: int, dmax: int) -> list[int]:
    """P(D_j = d) * 2^dmax for d = 0..dmax; D_j = trials to the j-th success, fair bits."""
    return [
        math.comb(dd - 1, j - 1) << (dmax - dd) if dd >= j else 0
        for dd in range(dmax + 1)
    ]


def clock_tv(h: int, l: int) -> tuple[Fraction, Fraction]:
    """Exact enclosure [lo, hi] of TV(D_(h+l), 2h + D_l); hi - lo = half the two tails."""
    j = h + l
    dmax = 2 * j + 2 * h + int(40 * math.sqrt(j)) + 400
    P = nb_pmf_scaled(j, dmax)
    Q = [0] * (2 * h) + [v << (2 * h) for v in nb_pmf_scaled(l, dmax - 2 * h)]
    den = 1 << dmax
    S = sum(abs(a - b) for a, b in zip(P, Q))
    tails = (den - sum(P)) + (den - sum(Q))
    return Fraction(S, 2 * den), Fraction(S + tails, 2 * den)


def max_pmf(j: int) -> Fraction:
    """max_d P(D_j = d); the pmf is unimodal with mode in [j, 2j]."""
    return max(
        Fraction(math.comb(dd - 1, j - 1), 1 << dd) for dd in range(j, 2 * j + 2)
    )


def clock_table() -> None:
    for h in (1, 2, 4, 8, 16):
        for l in (4, 8, 16, 32, 64, 128, 256, 512, 1024):
            lo, hi = clock_tv(h, l)
            a, b = l // 2, l - l // 2
            bound = 2 * h * max_pmf(a) * max_pmf(b)
            print(
                json.dumps(
                    {
                        "h": h,
                        "l": l,
                        "tv_lo": float(lo),
                        "tv_hi": float(hi),
                        "eric_bound": float(bound),
                        "eric_bound_exact_num_digits": len(str(bound.numerator)),
                        "h_over_l": h / l,
                        "sqrt_h_over_l": math.sqrt(h / l),
                    }
                )
            )


# ---------------------------------------------------------------- selfcheck


def selfcheck() -> None:
    for world in WORLDS:
        q, d = WORLDS[world]
        X = 1 << 9
        for name, kind, cap in world_labels(world, X, 9):
            f = labels(q, d, kind, cap, 2 * X + 64)
            for n in range(1, 2 * X + 64):
                y, seen, ex, h5 = n, [n], False, n == 5
                while True:
                    y = step(y, q, d)
                    if cap is not None and y > cap:
                        ex = True
                        break
                    h5 = h5 or y == 5
                    if y in seen:
                        break
                    seen.append(y)
                if kind == "stay":
                    want = 0 if ex else 1
                elif kind == "cyc":
                    want = 1 if ex or 1 in seen else 0
                else:
                    want = 0 if h5 else 1
                assert f[n] == want, (world, name, n, f[n], want)
    for world in ("3x+1", "3x-1", "3x+5"):
        q, d = WORLDS[world]
        for k in (9, 10, 11):
            X, N = 1 << k, (1 << k) // 32
            for name, kind, cap in world_labels(world, X, k):
                f = labels(q, d, kind, cap, 2 * X + N + 16)
                bz, bj = brute_errors(f, X, N)
                assert sum(copy_block_error(f, X, N)) == bz, (world, name, k)
                assert ones_error(f, X, N) == bj, (world, name, k)
    for world, (q, d) in WORLDS.items():
        for h in range(1, 8):
            rho = anchor_offset(q, d, h)
            z0 = climb((1 << h) * 1000 + rho, q, d, h)
            z1 = climb((1 << h) * 1001 + rho, q, d, h)
            assert z1 - z0 == q**h, (world, h)
    for u in range(1, 1 << 10):
        y, t, odds = u, 0, 0
        while odds < 3 and t < 10:
            odds += y & 1
            y = step(y, 3, 1)
            t += 1
        if odds == 3 and u < 2**t:
            for a in (1, 7, 100):
                yy = 2**t * a + u
                for _ in range(t):
                    yy = step(yy, 3, 1)
                assert yy == 27 * a + y and 0 <= y < 54
    # negative control: a mutated copy-block formula (weight Q everywhere) must disagree
    f = labels(3, -1, "cyc", None, 2 * 2048 + 64 + 16)
    bz, _ = brute_errors(f, 2048, 64)
    Q = 4
    bad = sum(
        Q * sum(f[2048 + r] != f[2048 + r + c] for r in range(2048 + 48))
        for c in range(1, 16)
    )
    assert bad != bz, "mutated formula not rejected"
    print("selfcheck ok; mutated-weight control rejected:", bad, "!=", bz)


def main(argv: list[str]) -> None:
    if not argv:
        raise SystemExit(__doc__)
    if argv[0] == "selfcheck":
        selfcheck()
    elif argv[0] == "clock":
        clock_table()
    elif argv[0] == "run":
        args = dict(zip(argv[1::2], argv[2::2]))
        hs = [int(v) for v in args.get("--hs", "1,2,3,4,6,8").split(",")]
        run(
            args["--world"],
            int(args["--k"]),
            int(args.get("--sample", "131072")),
            int(args.get("--full-upto", "16")),
            hs,
        )
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
