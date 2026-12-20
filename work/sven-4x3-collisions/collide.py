"""svenullrich n-4eb51b88df: centered 4x+3 collisions at reverse unit minima, and the sign of Z - X.

Definitions (from n-4eb51b88df / n-54e86f81fc; HLPhaseBudget).  Phase = odd offset; U_i = least unit score at i;
a minimum is a unit x (3 does not divide x) with K(x) = U_i; d_i is the digit with U_{i+1} = 3 U_i / 2^{d_i}, so the
"incoming" digit of X_{i+1} is d_i.  F_i = sup_k cost(i,k), cost(i,k) = sum_{j<k} U_i / (3 U_{i+j}).
Collision at phase j: x a unit minimum at j and 4x+3 an actual point at the same phase with K(4x+3) = 4 K(x)
(Sven's visitor (h,a) = (2,3)).  Target cases: (A) incoming 3, x = 7 mod 9, F <= 7/4; (B) incoming 2, x = 4 mod 9,
F <= 29/24.

Tree model (as in ../replay-anton-minphase/minphase.py): root N, phase b = -(odd steps to the first hit of N),
K_N(n) = N 2^t / 3^k, so U_b = N 2^{c_b} 3^b and "4x+3 at phase b with price 2" means k(4x+3) = k(x), t = c_b + 2.
The tree row ends at the root, so F_i is truncated there and dominated by the root terms (tiecost.py, "Model limit").
We therefore also report cost(i,m) and cost(i,m+1), m = odd steps of x and 4x+3 to their merger: F_i >= cost(i,k)
for every k, so cost(i,m) > target rules a collision out of the target case for any row agreeing up to i+m-1.
Exact window identity (Proved, paper): D_m(4x+3) = 4 D_m(x) - 3, with D_m(y) = sum_{r<m} K(y)/(3 K(S^r y)).

Computed, stdlib, exact Fractions; nothing Lean-checked.  Usage: python3 -I collide.py ../replay-anton-minphase/out_*.json
"""

from __future__ import annotations

import json
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "anton-tie-totals"))
from tiecharge import backward  # noqa: E402  (our own Pandoro231 code: Sven's backward Chain)
from tietotal import load  # noqa: E402

TARGET = {"A": Fraction(7, 4), "B": Fraction(29, 24)}


def v2(x: int) -> int:
    return (x & -x).bit_length() - 1


def syr(q: int, x: int) -> tuple[int, int]:
    y = q * x + 1
    e = v2(y)
    return y >> e, e


def place(
    q: int, n: int, orb: dict[int, tuple[int, int]], cap: int = 100000
) -> tuple[int, int] | None:
    """(offset b, halving exponent c) of n relative to the reference (first hit of an orbit point), or None."""
    x, j, o = n, 0, 0
    while j < cap and x < 10**30:
        hit = orb.get(x)
        if hit is not None:
            return hit[1] - o, j - hit[0]
        if x & 1:
            o += 1
            x = (q * x + 1) >> 1
        else:
            x >>= 1
        j += 1
        if x == 1 and 1 not in orb and q == 3:
            return None
    return None


def ref_orbit(r: dict) -> dict[int, tuple[int, int]]:
    q, a = r["q"], r["ref"]
    if r["root_only"]:
        return {a: (0, 0)}
    d: dict[int, tuple[int, int]] = {}
    x, i, o = a, 0, 0
    while x <= 10**21:
        d.setdefault(x, (i, o))
        if x & 1:
            o += 1
            x = (q * x + 1) >> 1
        else:
            x >>= 1
        i += 1
    return d


def merge_odd(q: int, u: int, v: int, cap: int = 100000) -> tuple[int, int, int] | None:
    """Lockstep odd steps (Syracuse) until u == v: (m, halvings of u, halvings of v)."""
    hu = hv = 0
    for m in range(cap):
        if u == v:
            return m, hu, hv
        u, e = syr(q, u)
        hu += e
        v, f = syr(q, v)
        hv += f
    return None


def defect_window(
    q: int, y: int, m: int, place_y: tuple[int, int], best: dict[int, int]
) -> Fraction | None:
    """D_m(y) = sum_{r<m} K(y)/(q K(S^r y)) using K(S^r y) = K(y) q^r / 2^{halvings}: exact, model-free."""
    tot = Fraction(0)
    h = 0
    for r in range(m):
        tot += Fraction(2**h, q ** (r + 1))
        y, e = syr(q, y)
        h += e
    return tot


def analyse(path: str) -> dict:
    with open(path) as f:
        r = json.load(f)
    q = r["q"]
    best = {int(b): int(c) for b, c in r["best"].items()}
    mins = {int(b): sorted(int(m) for m in v) for b, v in r["mins"].items()}
    allpts = {int(b): sorted(int(m) for m in v) for b, v in r["allpts"].items()}
    edge = r["edge"] if r["root_only"] else max(best)
    orb = ref_orbit(r)
    name = (
        f"q={q} {'root' if r['root_only'] else 'orbit of'} {r['ref']}, B={r['B']:.0e}"
    )

    def cost(b: int, k: int) -> Fraction | None:
        s = Fraction(0)
        for j in range(k):
            if b + j not in best or b + j > edge:
                return None
            s += Fraction(2 ** (best[b] - best[b + j]), q ** (j + 1))
        return s

    def trunc_F(b: int) -> tuple[Fraction, bool]:
        s, j = Fraction(0), 0
        while b + j in best and b + j <= edge:
            s += Fraction(2 ** (best[b] - best[b + j]), q ** (j + 1))
            j += 1
        return s, b + j > edge  # full run to the edge?

    rows = []
    nmins = 0
    for b in sorted(best):
        if b > edge:
            continue
        for x in mins[b]:
            nmins += 1
            px = place(q, x, orb)
            assert px == (b, best[b]), (name, b, x, px)
            y = 4 * x + 3
            py = place(q, y, orb)
            if py != (b, best[b] + 2):
                continue
            mg = merge_odd(q, x, y)
            assert mg is not None
            m, hx, hy = mg
            inc = best[b - 1] - best[b] if b - 1 in best else None
            out = best[b] - best[b + 1] if b + 1 in best and b + 1 <= edge else None
            # inherited: previous-phase minimum p with S p = x, gap 1, and 4p+3 colliding (then S(4p+3) = 4x+3)
            par = (2 * x - 1) // 3 if (2 * x - 1) % 3 == 0 else None
            inherited = bool(par and b - 1 in mins and par in mins[b - 1] and inc == 1)
            cls = (
                "A"
                if (inc == 3 and x % 9 == 7)
                else "B"
                if (inc == 2 and x % 9 == 4)
                else "other"
            )
            cm, cm1 = cost(b, m), cost(b, m + 1)
            F, full = trunc_F(b)
            Dx = defect_window(q, x, m, px, best)
            Dy = defect_window(q, y, m, py, best)
            if q == 3:
                assert Dy == 4 * Dx - 3, (x, Dx, Dy)  # window identity, exact
            rows.append(
                dict(
                    b=b,
                    x=x,
                    mod9=x % 9,
                    inc=inc,
                    out=out,
                    cls=cls,
                    unique=len(allpts[b]) == 1,
                    nmin=len(mins[b]),
                    gap=syr(q, x)[1],
                    m=m,
                    extra=hy - hx,
                    inherited=inherited,
                    cost_m=cm,
                    cost_m1=cm1,
                    F=F,
                    Ffull=full,
                    Dx=Dx,
                )
            )
    return dict(
        name=name,
        q=q,
        nmins=nmins,
        rows=rows,
        levels=sum(1 for b in best if b <= edge),
        mins=mins,
        edge=edge,
        path=path,
    )


def rays(res: dict) -> None:
    """Repeated collisions along one forward orbit (ray) of a minimum, and along Sven's backward Chain."""
    q, mins, edge = res["q"], res["mins"], res["edge"]
    coll = {r["x"]: r for r in res["rows"]}
    minset = {(b, x) for b, xs in mins.items() if b <= edge for x in xs}
    onorbit: set[int] = set()
    hits_by_start: dict[int, list[dict]] = {}
    for b, x0 in sorted(minset):
        y, bb, hits = x0, b, []
        while bb <= edge:
            if y in coll and coll[y]["b"] == bb:
                hits.append(coll[y])
            if y != x0:
                onorbit.add(y)
            y = syr(q, y)[0]
            bb += 1
        hits_by_start[x0] = hits
    leaves = [x for x in hits_by_start if x not in onorbit]
    for label, keep in (
        ("all collisions", lambda r: True),
        ("primary (not inherited)", lambda r: not r["inherited"]),
        ("cases A or B", lambda r: r["cls"] != "other"),
    ):
        cnt = Counter(sum(1 for h in hits_by_start[x] if keep(h)) for x in leaves)
        gaps: list[int] = []
        best_x, best_n = None, -1
        for x in leaves:
            hs = [h for h in hits_by_start[x] if keep(h)]
            gaps += [hs[i + 1]["b"] - hs[i]["b"] for i in range(len(hs) - 1)]
            if len(hs) > best_n:
                best_x, best_n = x, len(hs)
        ex = (
            [(h["b"], h["x"], h["cls"]) for h in hits_by_start[best_x] if keep(h)]
            if best_x
            else []
        )
        print(
            f"  rays ({len(leaves)} maximal forward orbits of minima), {label}: hits per ray {dict(sorted(cnt.items()))}; "
            f"spacing (phases) {dict(sorted(Counter(gaps).items())[:12])}{' ...' if len(set(gaps)) > 12 else ''}"
        )
        print(
            f"    max {best_n} on the ray of {best_x}: {ex[:8]}{' ...' if len(ex) > 8 else ''}"
        )
    if q != 3:
        return
    row = load(res["path"])
    X, Z = backward(row)
    L = len(row.offs) - 1
    idx = [i for i in range(L) if X[i] is not None and X[i + 1] is not None]
    hits = [
        (row.offs[i], X[i], coll[X[i]]["cls"])
        for i in idx
        if X[i] in coll and coll[X[i]]["b"] == row.offs[i]
    ]
    sp = [hits[k + 1][0] - hits[k][0] for k in range(len(hits) - 1)]
    print(
        f"  Sven backward Chain (phases {len(idx)}): collisions at X_i {len(hits)} "
        f"{dict(Counter(c for _, _, c in hits))}, spacing {dict(sorted(Counter(sp).items()))}"
    )
    ab = [h for h in hits if h[2] != "other"]
    print(f"    A/B on the Chain: {ab[:10]}")
    sgn: Counter[str] = Counter()
    five: Counter[int] = Counter()
    for i in idx:
        x, y, z = X[i], X[i + 1], Z[i]
        assert x is not None and y is not None
        ch = 3 * x + 1 - (y << row.d(i))
        sgn[
            "Z<X"
            if (z is not None and z < x)
            else "Z=X"
            if z == x
            else "Z>X"
            if z is not None
            else "Z undefined"
        ] += 1
        if z is not None and abs(z - x) in (2, 4):
            five[ch] += 1
    print(
        f"  Z vs X on the Chain: {dict(sgn)}; five-type pairs (|z-x| in 2,4) by charge {dict(sorted(five.items()))}"
    )


def fmt(v: Fraction | None) -> str:
    return "-" if v is None else f"{float(v):.4g}"


def report(res: dict) -> None:
    rows = res["rows"]
    print(
        f"\n### {res['name']}: {res['levels']} certified phases, {res['nmins']} unit minima tested, "
        f"{len(rows)} collisions"
    )
    if not rows:
        return
    by = Counter((r["cls"], r["inc"], r["mod9"]) for r in rows)
    print(
        "  (class, incoming d, x mod 9): count  ->  "
        + ", ".join(f"{k}: {v}" for k, v in sorted(by.items(), key=str))
    )
    print(
        f"  inherited along a gap-1 step from a colliding minimum at the previous phase: "
        f"{sum(r['inherited'] for r in rows)}; first gap of x: {dict(Counter(r['gap'] for r in rows))}; "
        f"unique minimum-price point: {sum(r['unique'] for r in rows)}"
    )
    for c in ("A", "B"):
        dep = sorted(-r["b"] for r in rows if r["cls"] == c)
        print(
            f"  case {c}: depths {dep}; density {len(dep) / res['levels']:.4f} per phase"
        )
    for c in ("A", "B"):
        sub = [r for r in rows if r["cls"] == c]
        t = TARGET[c]
        ok_m = [r for r in sub if r["cost_m"] is not None and r["cost_m"] <= t]
        ok_F = [r for r in sub if r["F"] <= t and r["Ffull"]]
        print(
            f"  case {c}: {len(sub)} collisions; cost(i,m) <= {t}: {len(ok_m)}; truncated F <= {t}: {len(ok_F)}"
            + (
                f"; min cost(i,m) = {fmt(min(r['cost_m'] for r in sub if r['cost_m'] is not None))}"
                if sub
                else ""
            )
        )
    print(
        "  | offset | x | x mod 9 | inc d | out d | class | gap | m | cost(i,m) | cost(i,m+1) | D_m(x) | trunc F | unique | inherited |"
    )
    print("  |---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    show = sorted(rows, key=lambda r: (r["cls"] == "other", r["x"]))[:12]
    for r in show:
        print(
            f"  | {r['b']} | {r['x']} | {r['mod9']} | {r['inc']} | {r['out']} | {r['cls']} | {r['gap']} | {r['m']} | "
            f"{fmt(r['cost_m'])} | {fmt(r['cost_m1'])} | {fmt(r['Dx'])} | {fmt(r['F'])}{'' if r['Ffull'] else '+'} | "
            f"{r['unique']} | {r['inherited']} |"
        )


def main(paths: list[str]) -> None:
    allrows: list[dict] = []
    for p in paths:
        res = analyse(p)
        report(res)
        rays(res)
        if res["q"] == 3:
            allrows += res["rows"]
    print("\n### q=3 totals")
    print(
        f"  collisions {len(allrows)}; by class {dict(Counter(r['cls'] for r in allrows))}; "
        f"min cost(i,m) overall {fmt(min((r['cost_m'] for r in allrows if r['cost_m'] is not None), default=None))}"
    )


if __name__ == "__main__":
    main(sys.argv[1:])
