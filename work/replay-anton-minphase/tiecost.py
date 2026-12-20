"""Tie phases vs HLPhaseBudget.cost (svenullrich n-15df370cee: tie => some cost n i k > 109/27).

Lean definition (Collatz/Ledger/HLPhaseBudget.lean, line 157):
    cost n i k = K(n i) * sum_{j<k} 1/(3 K(n (i+j)))      n i = a unit minimum at phase i, K(n i) = U_i
so cost(i,k) = sum_{j<k} U_i/(3 U_{i+j}) depends only on the row of minimum unit prices.  For q = 5, 7
(controls) the same normalisation with 3 -> q is used (it is the defect-sum normalisation of qx+1).

Model (as in minphase.py): U_b = N 2^c_b q^b at certified offset b (root model; controls use K(a)).
The row only exists up to the root (q = 3) or the last certified offset (controls), so every "sup over k"
here is a truncated sum.  In the root model U shrinks towards the root, so the truncated sup is dominated
by the terms near the root; we therefore also report local quantities:
  kstar(theta) = least k with cost(i,k) > theta (row to the edge offset -4, root-edge d=4 excluded);
  cost(i, m) and cost(i, m+4) with m = odd steps of a tied pair to its merge (the telescoping window:
  |x - y| <= cost(i, m) - 1/3 for a tie x, y; Lean Row.defect uses k+4).
A tie at phase i = two or more distinct odd points (units or not) with score U_i (allpts in out_*.json).
Computed, stdlib, exact Fractions; nothing Lean-checked.  Usage: python3 -I tiecost.py out_*.json
"""

from __future__ import annotations

import json
import sys
from collections.abc import Sequence
from fractions import Fraction

THETAS = {"11/3": Fraction(11, 3), "109/27": Fraction(109, 27), "7": Fraction(7)}


def T(q: int, x: int) -> int:
    return (q * x + 1) >> 1 if x & 1 else x >> 1


def merge_odd(q: int, u: int, v: int, cap: int = 200000) -> int:
    """Odd steps (equal for both, same offset) to the first common point of the T-trajectories."""
    ou = ov = 0
    for _ in range(cap):
        if u == v:
            assert ou == ov
            return ou
        ou += u & 1
        ov += v & 1
        u, v = T(q, u), T(q, v)
    raise ValueError("no merge")


def score_root(N: int, x: int) -> Fraction:
    """K_N(x) = N 2^t / 3^k at the first hit of N (q = 3 root model), by direct iteration."""
    t = k = 0
    while x != N:
        if x & 1:
            x = 3 * x + 1
            k += 1
        else:
            x >>= 1
            t += 1
    return Fraction(N * 2**t, 3**k)


def odd_traj_to(N: int, x: int) -> list[int]:
    """Odd points of the trajectory of odd x before reaching N."""
    out = []
    while x != N:
        if x & 1:
            out.append(x)
            x = 3 * x + 1
        else:
            x >>= 1
    return out


def fmt(f: Fraction) -> str:
    return f"{float(f):.4g}"


def analyse(path: str) -> None:
    r = json.load(open(path))
    q = r["q"]
    root = r["root_only"]
    best = {int(b): int(c) for b, c in r["best"].items()}
    edge = r["edge"] if root else max(best)
    name = f"q={q} {'root' if root else 'orbit of'} {r['ref']}, B={r['B']:.0e}"

    def ratio(i: int, j: int) -> Fraction:  # U_i / U_j
        return Fraction(2) ** (best[i] - best[j]) / q ** (j - i)

    def row(i: int, end: int) -> list[Fraction]:
        """Partial sums cost(i,1..L) along consecutive certified offsets i..end."""
        out, s, j = [], Fraction(0), i
        while j <= end and j in best:
            s += ratio(i, j) / q
            out.append(s)
            j += 1
        return out

    # --- hand checks of the definition (q = 3 root model only) ---
    if root:
        N = r["ref"]
        bs = sorted(b for b in best if b <= edge)
        nstep = 0
        for i in bs[-60:]:
            ci = row(i, 0)
            cn = row(i + 1, 0) if i + 1 in best else []
            d = best[i] - best[i + 1] if i + 1 in best else None
            for k in range(min(len(ci) - 1, len(cn))):
                # Row.cost_step: 3 cost(i,k+1) = 1 + 2^d cost(i+1,k)
                lhs = 3 * ci[k]
                assert d is not None
                rhs = 1 + (2**d) * (cn[k - 1] if k else 0)
                assert lhs == rhs, (i, k)
                nstep += 1
        nbud = ndef = 0
        for b in bs:
            pts = [p for p in r["allpts"].get(str(b), []) if p & 1]
            ci = row(b, 0)
            U = score_root(N, r["mins"][str(b)][0])
            for x in pts:
                Kx = score_root(N, x)
                assert Kx == U  # every recorded point is at the exact minimum price
                tr = odd_traj_to(N, x)
                Ks = [score_root(N, z) for z in tr]
                # defect formula in the root model: K(x) - x = K(x) sum_r 1/(3 K(S^r x))
                assert Kx - x == Kx * sum(Fraction(1, 3) / k for k in Ks)
                ndef += 1
                # Row.budget: U_i sum_{j<k} 1/(3K(S^j x)) <= cost(i,k)
                s = Fraction(0)
                for k, Kz in enumerate(Ks[: len(ci)]):
                    s += U / (3 * Kz)
                    assert s <= ci[k]
                    nbud += 1
        print(
            f"\n#### {name}\n\nDefinition checks: Row.cost_step identity {nstep} (i,k) pairs; defect formula "
            f"{ndef} points; Row.budget inequality {nbud} (point,k) pairs; all exact, all pass.\n"
        )
    else:
        print(f"\n#### {name} (control; cost normalised with 1/q)\n")

    # --- tied phases ---
    certified = sorted(b for b in best if b <= edge)
    tied = [b for b in certified if len(r["allpts"].get(str(b), [])) >= 2]
    lines = []
    for b in tied:
        ce = row(b, edge)
        reach = b + len(ce) - 1  # last offset reached by the consecutive certified run
        cr = row(b, 0) if root else ce
        ks = {
            t: next((k + 1 for k, s in enumerate(ce) if s > th), None)
            for t, th in THETAS.items()
        }
        pts = r["allpts"][str(b)]
        pairs = []
        for a in range(len(pts)):
            for c in range(a + 1, len(pts)):
                m = merge_odd(q, pts[a], pts[c])
                cm = ce[m - 1] if 0 < m <= len(ce) else None
                cm4 = ce[m + 3] if m + 4 <= len(ce) else None
                cm1 = ce[m] if m + 1 <= len(ce) else None
                pairs.append((m, cm, cm4, pts[a], pts[c], cm1))
        lines.append((b, reach, ce[-1], cr[-1], ks, pairs))

    full = [x for x in lines if x[1] == edge]
    print(
        f"Certified phases <= edge {len(certified)}; tied phases {len(tied)}; with a consecutive certified run "
        f"to the edge {len(full)} (others are cut by an uncertified offset; their sums are lower bounds).\n"
    )
    if not lines:
        return

    def bucket(vals: Sequence[Fraction | None]) -> str:
        v = [x for x in vals if x is not None]
        lo = sum(1 for x in v if x <= THETAS["11/3"])
        mid = sum(1 for x in v if THETAS["11/3"] < x <= THETAS["109/27"])
        hi7 = sum(1 for x in v if THETAS["109/27"] < x <= THETAS["7"])
        top = sum(1 for x in v if x > THETAS["7"])
        return f"{lo} / {mid} / {hi7} / {top} (of {len(v)})"

    hdr = "| quantity | <= 11/3 / (11/3,109/27] / (109/27,7] / > 7 | min | example at min (offset, n, k, cost) |"
    print(hdr)
    print("|---|---|---|---|")
    cut = [x for x in lines if x[1] != edge]
    if full:
        if root:
            v = [x[3] for x in full]
            j = min(range(len(v)), key=lambda t: v[t])
            print(
                f"| truncated sup to the root (offset 0), full runs | {bucket(v)} | {fmt(v[j])} "
                f"| ({full[j][0]}, {r['mins'][str(full[j][0])][0]}, {-full[j][0] + 1}, {fmt(v[j])}) |"
            )
        v = [x[2] for x in full]
        j = min(range(len(v)), key=lambda t: v[t])
        lab = (
            "truncated sup to the edge -4"
            if root
            else "truncated sup to the last certified offset"
        )
        print(
            f"| {lab}, full runs | {bucket(v)} | {fmt(v[j])} | ({full[j][0]}, "
            f"{r['mins'][str(full[j][0])][0]}, {full[j][1] - full[j][0] + 1}, {fmt(v[j])}) |"
        )
    if cut:
        v = [x[2] for x in cut]
        print(
            f"| partial sum up to an uncertified gap (lower bound only) | {bucket(v)} | {fmt(min(v))} "
            f"| run lengths {sorted(x[1] - x[0] + 1 for x in cut)} |"
        )
    allp = [p for x in lines for p in x[5]]
    print(
        f"| (tied pairs: {len(allp)}; merge odd count m min/max "
        f"{min(p[0] for p in allp)}/{max(p[0] for p in allp)}) | | | |"
    )
    for idx, lab, off in (
        (1, "cost(i, m), m = odd steps to merge, per tied pair", 0),
        (5, "cost(i, m+1), per tied pair (svenullrich n-5db86a55b3)", 1),
        (2, "cost(i, m+4), per tied pair", 4),
    ):
        v = [p[idx] for p in allp]
        ok = [(c, p, x[0]) for x in lines for p in x[5] if (c := p[idx]) is not None]
        if not ok:
            print(f"| {lab} | none in range | | |")
            continue
        mn = min(ok, key=lambda t: t[0])
        k = mn[1][0] + off
        print(
            f"| {lab} | {bucket(v)} | {fmt(mn[0])} | ({mn[2]}, {mn[1][3]}~{mn[1][4]}, {k}, {fmt(mn[0])}) |"
        )
    m1 = [(p[5], p, x[0]) for x in lines for p in x[5] if p[5] is not None]
    t133 = Fraction(13, 3)
    print(
        f"\ncost(i, m+1): {sum(1 for c, _, _ in m1 if c <= THETAS['109/27'])} of {len(m1)} pairs <= 109/27, "
        f"{sum(1 for c, _, _ in m1 if c <= t133)} <= 13/3"
    )
    for c, p, b in sorted(m1, key=lambda t: t[0])[:5]:
        print(
            f"  low m+1: offset {b}, pair {p[3]}~{p[4]}, m={p[0]}, cost(i,m)={fmt(p[1]) if p[1] is not None else '-'}, cost(i,m+1)={fmt(c)}"
        )
    for p, b in [
        (p, x[0])
        for x in lines
        for p in x[5]
        if p[1] is not None and p[1] <= THETAS["109/27"]
    ]:
        print(
            f"  borderline (cost(i,m) <= 109/27): offset {b}, pair {p[3]}~{p[4]}, m={p[0]}, cost(i,m)={fmt(p[1])}, cost(i,m+1)={fmt(p[5]) if p[5] is not None else 'cut'}"
        )
    print()
    for t in THETAS:
        kv = sorted(k for x in lines if (k := x[4][t]) is not None)
        never = sum(1 for x in lines if x[4][t] is None)
        base = []
        for b in certified:
            if b in tied:
                continue
            ce = row(b, edge)
            kk = next((k + 1 for k, s in enumerate(ce) if s > THETAS[t]), None)
            if kk is not None:
                base.append(kk)
        base.sort()
        med = kv[len(kv) // 2] if kv else None
        bmed = base[len(base) // 2] if base else None
        hist: dict[int, int] = {}
        for k in kv:
            hist[k] = hist.get(k, 0) + 1
        small = ", ".join(f"k={k}:{hist[k]}" for k in sorted(hist)[:6])
        print(
            f"- kstar({t}) at tied phases: min {kv[0] if kv else None}, median {med}, never within the run "
            f"{never}; histogram (smallest) {small}. Untied phases: min {base[0] if base else None}, "
            f"median {bmed} (of {len(base)})."
        )
    # smallest examples near the boundaries: window costs closest to 109/27 and to 7 from either side
    near = []
    for x in lines:
        b, ce = x[0], row(x[0], edge)
        for th in (THETAS["109/27"], THETAS["7"]):
            k = next((k for k, s in enumerate(ce) if s > th), None)
            if k is None:
                continue
            near.append((ce[k] - th, b, k + 1, ce[k], ce[k - 1] if k else Fraction(0)))
    near.sort()
    print(
        "\nClosest crossings (offset, n_i, k, cost(i,k-1) -> cost(i,k)):",
        "; ".join(
            f"({b}, {r['mins'][str(b)][0]}, {k}, {fmt(p)}->{fmt(c)})"
            for _, b, k, c, p in near[:4]
        ),
    )


if __name__ == "__main__":
    print("\n## Tie cost vs 109/27 and 7 (svenullrich n-15df370cee)\n")
    for p in sys.argv[1:]:
        analyse(p)
