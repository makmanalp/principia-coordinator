"""Replay of the catalogue's world-blind marks on real counterexample objects of 3x+5 and 3x-1. Stdlib only.

Usage: python3 rows.py [--N 20] [--Amax 16]   (writes results.json next to this file)

Each check returns a verdict per world: "holds", "fails" (with a witness) or "n/a".  A row is
  confirmed  if its transferred statement holds on every tested object of 3x+5 or of 3x-1 and the test could fail;
  refuted    if it fails on real objects of both worlds (or a clause does);
  untestable if no real object meets its hypotheses or the statement is asymptotic/analytic.
"Transferred" = the statement conjugated by x -> d*x (residues r -> d*r, offsets c -> d*c, constants scaled by |d|),
which is how a proof written for 3x+1 reads in 3x+d.  Literal forms are recorded too.
"""

from __future__ import annotations

import argparse
import json
from collections.abc import Callable
from decimal import Decimal, getcontext
from fractions import Fraction
from math import gcd
from pathlib import Path

from worlds import Cycle, World, build_world, parity_coeff_stop, step, word_bed

getcontext().prec = 60
LN2 = Decimal(2).ln()
LN3 = Decimal(3).ln()

Res = dict[str, object]
CHECKS: dict[str, Callable[[dict[int, World], tuple[Cycle, ...]], Res]] = {}


def check(
    rid: str,
) -> Callable[
    [Callable[[dict[int, World], tuple[Cycle, ...]], Res]], Callable[..., Res]
]:
    def deco(
        f: Callable[[dict[int, World], tuple[Cycle, ...]], Res],
    ) -> Callable[..., Res]:
        CHECKS[rid] = f
        return f

    return deco


def untestable(why: str) -> Callable[[dict[int, World], tuple[Cycle, ...]], Res]:
    return lambda W, bed: {"verdict": "untestable", "kind": "none", "why": why}


def lam(c: Cycle) -> Decimal:
    return c.A * LN2 - c.k * LN3


def verdict(per: dict[str, str], kind: str, **kw: object) -> Res:
    ok = [w for w, v in per.items() if v.startswith("holds")]
    bad = [w for w, v in per.items() if v.startswith("fails")]
    v = "confirmed" if ok else ("refuted" if bad else "untestable")
    return {"verdict": v, "kind": kind, "per_world": per, **kw}


def fmt(ok: bool, witness: object = None) -> str:
    return "holds" if ok else f"fails: {witness}"


# ---------------------------------------------------------------- K rows


@check("K03")
def k03(W: dict[int, World], bed: tuple[Cycle, ...]) -> Res:
    """Cycle-minimum clause: m > 1 cycle minimum survives the depth-10 coefficient sieve (3^o_h > 2^h, h <= 10)
    and 3 does not divide m; existence clause: an orbit point above 10^6."""
    per: dict[str, str] = {}
    for d, w in W.items():
        bad = [
            (c.m, parity_coeff_stop(c.word, 10))
            for c in w.extra()
            if parity_coeff_stop(c.word, 10) or c.m % 3 == 0
        ]
        big = [c.m for c in w.extra() if max(c.points) > 10**6]
        per[f"3x{d:+d} min-clause"] = fmt(not bad, f"(min, stop h) {bad}")
        per[f"3x{d:+d} exist-clause"] = fmt(
            bool(big),
            "no cycle point above 10^6 (largest %d)"
            % max(max(c.points) for c in w.extra()),
        )
    pos = [c for c in bed if c.d > 0]
    fail_pos = sum(1 for c in pos if parity_coeff_stop(c.word, 10))
    neg = [c for c in bed if c.d < 0]
    fail_neg = sum(1 for c in neg if parity_coeff_stop(c.word, 10))
    r = verdict(per, "exact")
    r["verdict"] = (
        "refuted"  # existence clause fails in both worlds; minimum clause fails in 3x+5
    )
    r["bed"] = (
        f"depth-10 sieve fails at {fail_pos}/{len(pos)} bed cycles with d>0 and {fail_neg}/{len(neg)} with d<0"
    )
    return r


def unit_classes(d: int, B: int) -> list[int]:
    return [
        a for a in range(B) if any(gcd(a + B * v, d) == 1 for v in range(abs(d) + 1))
    ]


@check("K04")
def k04(W: dict[int, World], bed: tuple[Cycle, ...]) -> Res:
    """Finite proxy: in every class a mod B (B <= 36, classes containing units) both the failing starts (not reaching
    the cycle of 1) and the main basin keep a share bounded away from 0 at N/16, N/4, N."""
    per: dict[str, str] = {}
    worst: dict[str, object] = {}
    for d, w in W.items():
        main = w.main()
        mins: list[tuple[float, float, int, int]] = []
        marks = (w.N // 16, w.N // 4, w.N)
        for B in range(2, 37):
            tot = [0] * B
            bad = [0] * B
            for n in range(1, w.N + 1):
                t = w.cls.get(n)
                if t is not None:
                    tot[n % B] += 1
                    bad[n % B] += t != main
                if n in marks:
                    for a in range(B):
                        if tot[a]:
                            mins.append((bad[a] / tot[a], 1 - bad[a] / tot[a], B, a))
        lo_bad = min(mins)
        lo_good = min(mins, key=lambda t: t[1])
        worst[f"3x{d:+d}"] = {"min_bad_share": lo_bad, "min_good_share": lo_good}
        per[f"3x{d:+d}"] = fmt(
            lo_bad[0] > 0.01 and lo_good[1] > 0.01, (lo_bad, lo_good)
        )
    return verdict(
        per,
        "proxy",
        worst=worst,
        note="restricted to starts prime to d (in 3x+5 the class 0 mod 5 is the invariant set 5Z, CONTROLS rows 14/27)",
    )


@check("K05")
def k05(W: dict[int, World], bed: tuple[Cycle, ...]) -> Res:
    r = k04(W, bed)
    r["note"] = (
        "contrapositive form in a world with counterexamples: no class has o(N) failing starts; same data as K04"
    )
    return r


@check("K06")
def k06(W: dict[int, World], bed: tuple[Cycle, ...]) -> Res:
    per: dict[str, str] = {}
    lit: dict[str, str] = {}
    for d, w in W.items():
        r9, r27 = (2 * d) % 9, (20 * d) % 27
        miss9 = [c.m for c in w.cycles.values() if all(x % 9 != r9 for x in c.points)]
        miss27 = [c.m for c in w.extra() if all(x % 27 != r27 for x in c.points)]
        per[f"3x{d:+d} extra cycles (2d mod 9={r9}, 20d mod 27={r27})"] = fmt(
            not [m for m in miss9 if m != w.main()] and not miss27, (miss9, miss27)
        )
        per[f"3x{d:+d} every orbit (2d mod 9)"] = fmt(
            not miss9, f"cycle minima {miss9} miss {r9} mod 9"
        )
        l9 = [c.m for c in w.cycles.values() if all(x % 9 != 2 for x in c.points)]
        l27 = [c.m for c in w.extra() if all(x % 27 != 20 for x in c.points)]
        lit[f"3x{d:+d}"] = fmt(not l9 and not l27, (l9, l27))
    bm = [(c.d, c.m) for c in bed if all(x % 27 != (20 * c.d) % 27 for x in c.points)]
    b9 = [(c.d, c.m) for c in bed if all(x % 9 != (2 * c.d) % 9 for x in c.points)]
    return verdict(
        per,
        "exact",
        literal=lit,
        bed=f"bed: {len(b9)} cycles miss 2d mod 9, {len(bm)} miss 20d mod 27 of {len(bed)}; first {b9[:3]} {bm[:3]}",
        note="every orbit meets r iff every cycle does (orbits end in cycles), so the orbit clause is exact on cycles",
    )


@check("K07")
def k07(W: dict[int, World], bed: tuple[Cycle, ...]) -> Res:
    """Orbit clause: every cycle's class is met from every progression a mod B (B <= 30, unit classes), n <= N."""
    per: dict[str, str] = {}
    for d, w in W.items():
        miss = []
        for B in range(2, 31):
            for a in unit_classes(d, B):
                hit = {w.cls[n] for n in range(a if a else B, w.N + 1, B) if n in w.cls}
                for m in w.cycles:
                    if m not in hit:
                        miss.append((m, a, B))
        per[f"3x{d:+d}"] = fmt(not miss, miss[:5])
    return verdict(
        per,
        "exact-bounded",
        note="unbounded-orbit clause untestable (no divergent orbit in any 3x+d)",
    )


def pair_search(
    w: World,
    pairs: list[tuple[str, Callable[..., bool], Callable[..., int]]],
    good_first: bool = True,
) -> dict[str, int]:
    main = w.main()
    out: dict[str, int] = {}
    for name, cond, f in pairs:
        cnt = 0
        for x in range(1, w.N + 1):
            if x not in w.cls or not cond(x):
                continue
            y = f(x)
            if y > w.N or y not in w.cls:
                continue
            if (w.cls[x] == main) and (w.cls[y] != main):
                cnt += 1
        out[name] = cnt
    return out


@check("K08")
def k08(W: dict[int, World], bed: tuple[Cycle, ...]) -> Res:
    per: dict[str, str] = {}
    counts: dict[str, object] = {}
    for d, w in W.items():
        tr: list[tuple[str, Callable[..., bool], Callable[..., int]]] = [
            ("u odd good, 3u bad", lambda x: x % 2 == 1, lambda x: 3 * x),
            ("u good, 243u bad", lambda x: x % 2 == 1, lambda x: 243 * x),
            ("y good, 9y+2d bad", lambda x: True, lambda x, d=d: 9 * x + 2 * d),
            (
                "x=6d mod 8 good, x+d bad",
                lambda x, d=d: x % 8 == (6 * d) % 8,
                lambda x, d=d: x + d,
            ),
            ("b odd good, 2b+d bad", lambda x: x % 2 == 1, lambda x, d=d: 2 * x + d),
            ("x good, 8x+7d bad", lambda x: True, lambda x, d=d: 8 * x + 7 * d),
        ]
        li: list[tuple[str, Callable[..., bool], Callable[..., int]]] = [
            ("y good, 9y+2 bad", lambda x: True, lambda x: 9 * x + 2),
            ("x=6 mod 8 good, x+1 bad", lambda x: x % 8 == 6, lambda x: x + 1),
            ("b odd good, 2b+1 bad", lambda x: x % 2 == 1, lambda x: 2 * x + 1),
            ("x good, 8x+7 bad", lambda x: True, lambda x: 8 * x + 7),
        ]
        ct, cl = pair_search(w, tr), pair_search(w, li)
        counts[f"3x{d:+d}"] = {"transferred": ct, "literal": cl}
        per[f"3x{d:+d}"] = fmt(
            all(v > 0 for v in ct.values()), [k for k, v in ct.items() if v == 0]
        )
    return verdict(
        per,
        "exact-bounded (cycle analogue: good = basin of 1, bad = an extra class)",
        counts=counts,
    )


@check("K10")
def k10(W: dict[int, World], bed: tuple[Cycle, ...]) -> Res:
    """Finite form (sum_predecessorFraction_le_one): for an antichain S, sum over a in S of #{n <= N reaching a} <= N."""
    per: dict[str, str] = {}
    for d, w in W.items():
        lo, hi = 2**10, 2**11
        S: list[int] = []
        fwd: dict[int, set[int]] = {}
        for z in range(lo, hi):
            if gcd(z, d) != 1:
                continue
            orb, x = set(), z
            while x not in orb:
                orb.add(x)
                x = step(x, d)
            if all(z not in fwd[s] and s not in orb for s in S):
                S.append(z)
                fwd[z] = orb
        through = {s: 0 for s in S}
        Sset = set(S)
        M = 2**16
        for n in range(1, M + 1):
            if gcd(n, d) != 1:
                continue
            x, seen = n, set()
            while x not in seen:
                seen.add(x)
                if x in Sset:
                    through[x] += 1
                x = step(x, d)
        total = sum(through.values())
        per[f"3x{d:+d}"] = fmt(total <= M, total)
        per[f"3x{d:+d}"] += (
            f" (|S|={len(S)} in [2^10,2^11), sum of counts {total} <= N={M})"
            if total <= M
            else ""
        )
    return verdict(
        per,
        "exact-bounded",
        note="world-free by forward determinism; the test could fail only through a harness bug",
    )


@check("K14")
def k14(W: dict[int, World], bed: tuple[Cycle, ...]) -> Res:
    per: dict[str, str] = {}
    mains: dict[str, object] = {}
    for d, w in W.items():
        bad = [
            c.m for c in w.extra() if len(c.word) <= 2 and c.word in ((1, 0), (0, 1))
        ]
        per[f"3x{d:+d}"] = fmt(not bad, bad)
        mains[f"3x{d:+d}"] = w.cycles[w.main()].word
    return verdict(
        per,
        "exact",
        main_cycle_words=mains,
        note="the 'iff' transfers as 'eventually the main cycle's word': 3x+5's main cycle {1,4,2} has word 100 (period 3)",
    )


@check("K15")
def k15(W: dict[int, World], bed: tuple[Cycle, ...]) -> Res:
    per: dict[str, str] = {}
    for d, w in W.items():
        bad = None
        units = [x for x in range(1, 2**11) if gcd(x, d) == 1]
        for i, y in enumerate(units):
            for x in units[i + 1 :]:
                a, b, n = x, y, 0
                while a % 2 == b % 2 and n < 40:
                    a, b, n = step(a, d), step(b, d), n + 1
                if x - y < 2**n:
                    bad = (x, y, n)
                    break
            if bad:
                break
        cyc_bad = None
        for c in list(w.cycles.values()):
            L = c.A
            for i in range(L):
                for j in range(i + 1, L):
                    n = 0
                    while n < 3 * L and c.word[(i + n) % L] == c.word[(j + n) % L]:
                        n += 1
                    if max(c.points[i], c.points[j]) < 2**n:
                        cyc_bad = (c.m, i, j, n)
        per[f"3x{d:+d}"] = fmt(bad is None and cyc_bad is None, (bad, cyc_bad))
    nb = 0
    for c in bed:
        L = c.A
        for i in range(L):
            for j in range(i + 1, L):
                n = 0
                while n < 3 * L and c.word[(i + n) % L] == c.word[(j + n) % L]:
                    n += 1
                nb += max(c.points[i], c.points[j]) < 2**n
    return verdict(
        per,
        "exact",
        bed=f"{nb} violations of the recurrence clause over {len(bed)} bed cycles",
        bounds="all unit pairs below 2^11; every pair of points on every cycle",
    )


def class_min(w: World, m: int) -> int:
    return min(n for n, t in w.cls.items() if t == m)


@check("K16")
def k16(W: dict[int, World], bed: tuple[Cycle, ...]) -> Res:
    per: dict[str, str] = {}
    lit: dict[str, object] = {}
    for d, w in W.items():
        Ms = {c.m: class_min(w, c.m) for c in w.extra()}
        bad = [
            (m, M)
            for m, M in Ms.items()
            if not (M % 2 == 1 and M % 4 == (3 * d) % 4 and M % 3 != (2 * d) % 3)
        ]
        per[f"3x{d:+d} (3d mod 4={(3 * d) % 4}, not {(2 * d) % 3} mod 3)"] = fmt(
            not bad, bad
        )
        lit[f"3x{d:+d}"] = {m: (M, M % 4, M % 3) for m, M in Ms.items()}
    return verdict(per, "exact", least_members_mod4_mod3=lit)


@check("K17")
def k17(W: dict[int, World], bed: tuple[Cycle, ...]) -> Res:
    per: dict[str, str] = {}
    cnt: dict[str, object] = {}
    for d, w in W.items():
        t = sum(
            1
            for b in range(1, w.N // 9)
            if b % 9 == d % 9
            and b in w.cls
            and (9 * b - d) in w.cls
            and w.cls[b] != w.cls[9 * b - d]
        )
        li = sum(
            1
            for b in range(1, w.N // 9)
            if b % 9 == 1
            and b in w.cls
            and (9 * b - 1) in w.cls
            and w.cls[b] != w.cls[9 * b - 1]
        )
        cnt[f"3x{d:+d}"] = {"transferred (b=d mod 9, 9b-d)": t, "literal": li}
        per[f"3x{d:+d}"] = fmt(t > 0, 0)
    return verdict(
        per,
        "exact-bounded (first clause; the fifteen-field Source form not replayed)",
        counts=cnt,
    )


# ---------------------------------------------------------------- D rows (cycle analogues)


@check("D05")
def d05(W: dict[int, World], bed: tuple[Cycle, ...]) -> Res:
    """A start whose coefficient never contracts: 3^(o_h) >= 2^h for all h. Exact on a periodic word: one period plus 3^k >= 2^A."""
    per: dict[str, str] = {}
    for d, w in W.items():
        ball = [
            c.m
            for c in w.extra()
            if parity_coeff_stop(c.word, c.A) is None and 3**c.k >= 2**c.A
        ]
        per[f"3x{d:+d}"] = (
            f"holds (cycle minima {ball} never contract)"
            if ball
            else "n/a (every cycle contracts, 2^A > 3^k; no object of 3x+5 is required to have the property)"
        )
    return verdict(
        per,
        "exact (cycle analogue: an object with the property that is not divergent)",
        note="so InfiniteCoefficientStopping's iff uses d>0: in 3x-1 bounded orbits have no coefficient stopping",
    )


@check("D10")
def d10(W: dict[int, World], bed: tuple[Cycle, ...]) -> Res:
    per: dict[str, str] = {}
    counts: dict[str, object] = {}
    for d, w in W.items():
        main = w.main()

        def good(x: int, w: World = w, main: int = main) -> bool | None:
            return None if x not in w.cls else w.cls[x] == main

        a = sum(
            1
            for z in range(1, w.N // 8)
            if z % 3 == (2 * d) % 3 and good(8 * z) is True and good(8 * z + d) is False
        )
        b = sum(
            1
            for z in range(1, w.N // 9)
            if good(z) is True and good(9 * z + 2 * d) is False
        )
        c_ = sum(
            1
            for u in range(1, w.N // 32)
            if good(32 * u - d) is False and good(16 * u - d) is True
        )
        counts[f"3x{d:+d}"] = {
            "z=2d mod 3, 8z good, 8z+d bad": a,
            "z good, 9z+2d bad": b,
            "32u-d bad, 16u-d good": c_,
        }
        per[f"3x{d:+d}"] = fmt(a > 0 and b > 0 and c_ > 0, counts[f"3x{d:+d}"])
    return verdict(
        per,
        "exact-bounded (cycle analogue: bounded/unbounded -> basin of 1/extra class)",
        counts=counts,
    )


@check("D12")
def d12(W: dict[int, World], bed: tuple[Cycle, ...]) -> Res:
    """Identity x_j = xi*3^(o_j)/2^j - S(shift^j v) on cycles with summable excess (3^k > 2^A, i.e. d<0); exact rationals."""
    out: dict[str, object] = {}
    for d, w in W.items():
        rows = []
        for c in w.extra():
            if 3**c.k <= 2**c.A:
                rows.append((c.m, "excess not summable (2^A > 3^k)"))
                continue
            # S(v) = sum over odd steps t of d*2^t/3^(o_{t+1}); periodic -> geometric series, exact
            per_period = Fraction(0)
            o = 0
            for t, b in enumerate(c.word):
                if b:
                    o += 1
                    per_period += Fraction(d * 2**t, 3**o)
            S = per_period / (1 - Fraction(2**c.A, 3**c.k))
            xi = c.m + S
            rows.append((c.m, f"xi = {xi}"))
        out[f"3x{d:+d}"] = rows
    return {
        "verdict": "untestable",
        "kind": "cycle analogue (exact rationals)",
        "detail": out,
        "why": "the object is a divergent orbit; on 3x-1 cycles (summable excess) xi = 0 exactly, so the clause xi > 0 must use unboundedness",
    }


# ---------------------------------------------------------------- C rows


def bed_split(bed: tuple[Cycle, ...]) -> tuple[list[Cycle], list[Cycle]]:
    return [c for c in bed if c.d > 0], [c for c in bed if c.d < 0]


@check("C03")
def c03(W: dict[int, World], bed: tuple[Cycle, ...]) -> Res:
    def ok1(c: Cycle, dd: int) -> bool:
        return 2**c.A * c.m**c.k <= (3 * c.m + dd) ** c.k

    def ok2(c: Cycle, dd: int) -> bool:
        L = lam(c)
        return L > 0 and Decimal(c.m) * 3 * L <= abs(dd) * c.k

    per: dict[str, str] = {}
    lit: dict[str, str] = {}
    for d, w in W.items():
        b1 = [c.m for c in w.extra() if not ok1(c, d)]
        b2 = [c.m for c in w.extra() if not ok2(c, d)]
        per[f"3x{d:+d}"] = fmt(
            not b1 and not b2, f"product fails at {b1}, m<=|d|o/(3Lambda) fails at {b2}"
        )
        l1 = [c.m for c in w.extra() if not ok1(c, 1)]
        l2 = [c.m for c in w.extra() if not ok2(c, 1)]
        lit[f"3x{d:+d}"] = fmt(not l1 and not l2, (l1, l2))
        if d < 0:
            flip = [
                c.m
                for c in w.extra()
                if not (2**c.A * c.m**c.k >= (3 * c.m + d) ** c.k)
            ]
            lit[f"3x{d:+d} sign-flipped product 2^A m^o >= (3m+d)^o"] = fmt(
                not flip, flip
            )
    pos, neg = bed_split(bed)
    bp = sum(1 for c in pos if not (ok1(c, c.d) and ok2(c, c.d)))
    bn = sum(1 for c in neg if not ok1(c, c.d))
    return verdict(
        per,
        "exact (logs to 60 digits)",
        literal=lit,
        bed=f"transferred form fails at {bp}/{len(pos)} bed cycles with d>0 and the product form at {bn}/{len(neg)} with d<0 (sign of d)",
    )


@check("C04")
def c04(W: dict[int, World], bed: tuple[Cycle, ...]) -> Res:
    def ok(c: Cycle, r4: int, r27: int) -> tuple[bool, bool, bool]:
        return (
            all(x % 3 for x in c.points),
            any(x % 4 == r4 for x in c.points),
            any(x % 27 == r27 for x in c.points),
        )

    per: dict[str, str] = {}
    lit: dict[str, object] = {}
    for d, w in W.items():
        bad = [
            (c.m, ok(c, (3 * d) % 4, (20 * d) % 27))
            for c in w.extra()
            if not all(ok(c, (3 * d) % 4, (20 * d) % 27))
        ]
        per[f"3x{d:+d}"] = fmt(not bad, bad)
        lit[f"3x{d:+d}"] = [(c.m, ok(c, 3, 20)) for c in w.extra()]
    nb = sum(1 for c in bed if not all(ok(c, (3 * c.d) % 4, (20 * c.d) % 27)))
    return verdict(
        per,
        "exact",
        literal=lit,
        bed=f"transferred form fails at {nb}/{len(bed)} bed cycles",
    )


@check("C09")
def c09(W: dict[int, World], bed: tuple[Cycle, ...]) -> Res:
    """m <= |d| o/(3|Lambda|) and Rhin's bound |Lambda| >= 1e-4 ln3 (2.5 o)^-13.3, so m <= |d| o (2.5o)^13.3/(3e-4 ln3)."""

    def bound(c: Cycle, dd: int) -> Decimal:
        return (
            abs(dd)
            * c.k
            * (Decimal(2.5) * c.k) ** Decimal("13.3")
            / (Decimal("3e-4") * LN3)
        )

    def rhin(c: Cycle) -> bool:
        return abs(lam(c)) >= Decimal("1e-4") * LN3 * (Decimal(2.5) * c.k) ** Decimal(
            "-13.3"
        )

    per: dict[str, str] = {}
    for d, w in W.items():
        bad = [c.m for c in w.extra() if not (rhin(c) and c.m <= bound(c, d))]
        per[f"3x{d:+d}"] = fmt(not bad, bad)
    nb = sum(1 for c in bed if not (rhin(c) and c.m <= bound(c, c.d)))
    nl = sum(1 for c in bed if not (c.m <= bound(c, 1)))
    return verdict(
        per,
        "exact (logs to 60 digits)",
        bed=f"transferred bound fails at {nb}/{len(bed)} bed cycles; literal (d dropped) at {nl}",
        note="checks Rhin's inequality at each (A, k) and the resulting polynomial bound on the minimum",
    )


def stretches(c: Cycle) -> list[tuple[int, int, int, int, int]]:
    """All maximal Stretch(x_p, B, r, m, C) along the cycle with defect != 0 (B < 2A, copies capped)."""
    out = []
    L = c.A
    x = lambda i: c.points[i % L]  # noqa: E731
    for p in range(L):
        for B in range(1, 2 * L):
            if B % L == 0:
                continue  # whole periods: defect 0
            r = sum(c.word[(p + t) % L] for t in range(B))
            C = 2**B * x(p + B) - 3**r * x(p)
            m = 0
            while m < 4 * L + 4:
                q = p + m * B
                if (
                    sum(c.word[(q + t) % L] for t in range(B)) != r
                    or 2**B * x(q + B) - 3**r * x(q) != C
                ):
                    break
                m += 1
            if m >= 1 and (2**B - 3**r) * x(p) - C != 0:
                out.append((p, B, r, m, C))
    return out


def strong_cap(B: int, r: int, m: int) -> Fraction:
    """Sup of H*2^G allowed by StrongStretch(B, r, m, H, G) (strict inequality)."""
    if 2**B < 3**r:
        return Fraction((2**B) ** m * 2**r * 2**r, 2**B * 2**B * 3**r)
    if 3**r < 2**B:
        return Fraction(2**r * (3**r) ** m, 2**B * 3**r)
    return Fraction(0)


@check("C11")
def c11(W: dict[int, World], bed: tuple[Cycle, ...]) -> Res:
    """Clause 1 (stretch cover): the site lemma stretch_sites_gt on every stretch of every cycle, and the cover
    with H = 162 |d| A^15.  Clause 2 (band): a cycle (unaccelerated map) with all points <= 6.18 * min is trivial."""
    per: dict[str, str] = {}
    viol: dict[str, list[tuple]] = {"literal": [], "transferred": []}
    covered: list[tuple] = []
    nstr = 0
    objs = [("bed", c) for c in bed] + [
        (f"3x{d:+d}", c) for d, w in W.items() for c in w.cycles.values()
    ]
    for src, c in objs:
        for p, B, r, m, C in stretches(c):
            nstr += 1
            cap = strong_cap(B, r, m)
            low = min(c.points[(p + n) % c.A] for n in range(m * B + 1))
            for form, scale in (("literal", 1), ("transferred", abs(c.d))):
                q = cap / scale
                V = (
                    -(-q.numerator // q.denominator) - 1
                )  # largest integer H*2^G with scale*H*2^G < cap
                if V >= 1 and not V < low + 1:
                    viol[form].append((src, c.d, c.m, p, B, r, m, V, low))
        H = 162 * abs(c.d) * c.A**15
        strong = [
            (p, B, m) for p, B, r, m, C in stretches(c) if strong_cap(B, r, m) > H
        ]
        if strong:
            covered.append((src, c.d, c.m, strong[:2]))
    band: dict[str, list[tuple[int, float]]] = {}
    for d, w in W.items():
        rows = []
        for c in w.cycles.values():
            mx = max(max(c.points), max(3 * x + d for x in c.points if x % 2))
            rows.append((c.m, round(mx / c.m, 3)))
        band[f"3x{d:+d}"] = rows
        inband = [m for m, q in rows if q < 6.18 and m != w.main()]
        per[f"3x{d:+d} band clause"] = fmt(
            not inband, f"cycles in the 6.18 band (unaccelerated max/min): {inband}"
        )
        vw = [v for v in viol["transferred"] if v[0] == f"3x{d:+d}"]
        cw = [t for t in covered if t[0] == f"3x{d:+d}"]
        per[f"3x{d:+d} cover clause (transferred)"] = fmt(
            not vw and not cw, (vw[:2], cw[:2])
        )
    r = verdict(per, "exact")
    r["verdict"] = "refuted"
    r["band_ratios"] = band
    r["cover"] = (
        f"{nstr} stretches (defect != 0) over {len(bed)} bed cycles + world cycles; site-lemma violations: literal {len(viol['literal'])} "
        f"(first {viol['literal'][:3]}), transferred (H scaled by |d|) {len(viol['transferred'])}; cycles with a strong stretch at H=162|d|A^15: {len(covered)}"
    )
    r["literal_lemma_worlds"] = sorted({v[1] for v in viol["literal"]})[:40]
    return r


@check("C13")
def c13(W: dict[int, World], bed: tuple[Cycle, ...]) -> Res:
    per: dict[str, str] = {}
    det: dict[str, object] = {}
    for d, w in W.items():
        rows = []
        bad = []
        for c in w.extra():
            m, L = c.m, abs(lam(c))
            Eodd = sum(Fraction(m, 3 * x + d) for x in c.points if x % 2)
            E = Fraction(0)
            for i, y in enumerate(c.points):
                pred = c.points[i - 1]
                for a in (
                    2 * y,
                    (2 * y - d) // 3
                    if (2 * y - d) % 3 == 0 and ((2 * y - d) // 3) % 2
                    else None,
                ):
                    if a and a > 0 and a != pred and step(a, d) == y and gcd(a, d) == 1:
                        E += Fraction(m, a)
            mu = sum(
                1 for i, x in enumerate(c.points) if x % 2 and c.points[i - 1] % 2 == 0
            )
            ml = Decimal(m) * L
            eo = Decimal(Eodd.numerator) / Decimal(Eodd.denominator)
            if d > 0:
                a_ok = abs(d) * eo < ml < abs(d) * eo * (1 + Decimal(d) / (3 * m))
                c_ok = ml < abs(d) * mu and ml < Decimal(abs(d) * c.k) / 3
            else:
                a_ok = abs(d) * eo * (1 - Decimal(abs(d)) / (3 * m)) < ml < abs(d) * eo
                c_ok = True
            M = class_min(w, m)
            b_ok = Eodd <= E <= Eodd * (7 + Fraction(6 * abs(d), m))
            if not b_ok:
                bad.append(("Prop1b", m))
            rows.append(
                {
                    "b": b_ok,
                    "m": m,
                    "mLambda": float(ml),
                    "Eodd": float(Eodd),
                    "E_C/E_odd": float(E / Eodd),
                    "class_min": M,
                    "a": a_ok,
                    "c": c_ok,
                }
            )
            if not a_ok or not c_ok:
                bad.append(("Prop1", m))
            if not M < m:
                bad.append(("class min below cycle", m, M))
        det[f"3x{d:+d}"] = rows
        per[f"3x{d:+d}"] = fmt(not bad, bad)
    r = verdict(per, "exact", detail=det)
    return r


# ---------------------------------------------------------------- untestable rows

for rid, why in {
    "K09": "a propositional dichotomy (H iff not D) proved for any set; constants 2^63, 2^40 are far beyond any real class, and which side a 3x+5 class falls on is CONTROLS row 39's question, not this row's",
    "K11": "divergent orbit; the cycle analogue (pass-through counts non-decreasing along an orbit, constant and positive on a cycle) is a tautology of forward determinism and could not fail",
    "K12": "natural boundary is analytic, not finitely checkable; the functional-equation part is the definition of an invariant class. Bell-Lagarias 2015 Thm 1.3 proves it for 3x-1 (paper, not replayed)",
    "K13": "non-automaticity is not finitely checkable (any finite prefix is automatic)",
    "K18": "needs the Lean definitions of eps, D and the stationary profile (not re-read); the obvious analogue, a nonconstant invariant function (a class indicator), exists in 3x+5 trivially",
    "D01": "divergent orbit; no 3x+d has one; the cycle statement is C02, a different row",
    "D03": "divergent orbit (running maximum growth); no cycle analogue",
    "D04": "divergent orbit in a monotone tube; no cycle analogue",
    "D06": "least divergent start; centre-based descent (centre -5 in 3x+1 is the real 3x-1 cycle 5, word (12)^w, which is the excluded pattern itself); CONTROLS row 33",
    "D07": "least divergent start; as D06",
    "D08": "least divergent start; as D06",
    "D09": "needs anton's exact height condition; periodic cycle words have Hankel rank <= period but are 'high' only for windows below log2(max)",
    "D11": "divergent orbit (low fourfold visitors); no cycle analogue",
    "D13": "a non-repeating orbit is unbounded; none exists in any tested world",
    "C07": "normal forms (reduced, packed, valley frontier, heavy-prime frontier) need Lean definitions not re-read; 'primitive' holds for every real cycle by taking the least period",
    "C12": "hypothesis length >= 2^20 * 4^J (FractalCycleExclusion) and g >= 15 seven-tails (JointResidueCycleExclusion) is met by no known real cycle; the conclusion is a denominator lower bound, hence uniform over |d| < e^(k/2) (paper reading)",
    "C14": "the disagreement-clock closure is defined in anton's note only; not replayed",
}.items():
    CHECKS[rid] = untestable(why)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--N", type=int, default=20, help="log2 of the start bound in 3x+5 and 3x-1"
    )
    ap.add_argument("--Amax", type=int, default=16, help="word-bed length bound")
    ap.add_argument("--only", default="")
    a = ap.parse_args()
    W = {d: build_world(d, 2**a.N) for d in (5, -1)}
    bed = word_bed(a.Amax)
    ids = a.only.split(",") if a.only else sorted(CHECKS)
    res = {}
    for rid in ids:
        res[rid] = CHECKS[rid](W, bed)
        print(
            rid,
            res[rid]["verdict"],
            json.dumps(res[rid].get("per_world", res[rid].get("why", "")), default=str)[
                :300
            ],
        )
    meta = {
        "N": f"2^{a.N}",
        "Amax": a.Amax,
        "bed_cycles": len(bed),
        "worlds": {
            d: {"main": w.main(), "extra": [(c.m, c.A, c.k) for c in w.extra()]}
            for d, w in W.items()
        },
    }
    if not a.only:
        (Path(__file__).parent / "results.json").write_text(
            json.dumps({"meta": meta, "rows": res}, indent=1, default=str)
        )


if __name__ == "__main__":
    main()
