"""Replay of anton's minimum-phase claims (chat ee75fa2c, correction c8619f38; setup 7ca378fa).

Written from the Lean definitions only (Collatz/Ledger/MinimumScorePhases.lean,
MinimumScorePhaseArithmetic.lean, MinimumShortcutScore.lean); nothing here is Lean-checked.

Lean objects.
  shortcutStep T(n) = n/2 (n even), (3n+1)/2 (n odd).
  shortcutEndpointScore m n = T^m(n) * 2^m / 3^(odd steps among the first m)   (nondecreasing in m)
  shortcutLimitScore K(n) = sup_m of that; finite on an escaping orbit.
  ShortcutOddOffset a n b : exists i j, T^i a = T^j n and b = oddcount(i,a) - oddcount(j,n).
  Minimum at offset b: a unit (not 3 | v) at offset b minimizing K.  d_b: K(n_{b+1}) = 3/2^d K(n_b),
  with syracuseExponent(n_b) <= d_b <= leastOddUnitParentExponent(n_{b+1}) <= 4 (Lean-proved).

Computable model (K is infinite on real orbits, so K itself cannot be evaluated).
  q = 3, "tree of a root N": the component is replaced by the set of n whose trajectory first hits N,
  with offset b = -(odd steps to N) and K_N(n) = N * 2^t / 3^k (the endpoint score at the hit).  This is
  exactly K(n) = K(N) 2^t/3^k with K(N) := N, the relation the Lean proofs use.  K_N(n) >= n, so a level
  whose best score S satisfies S <= B is certified exact when all n <= B are enumerated (ties included).
  Root N = 1 is "all positive integers"; other roots give sub-components.
  q = 5, 7 (controls): genuine (empirically) escaping components, the 5x+1 orbit of 7 and the 7x+1
  orbit of 3.  n is in the component if its trajectory hits the first M orbit points before exceeding
  LIMIT; K(n) = K(a) q^b 2^c with b = o_i - o_j, c = j - i.  K(a) is the prefix score at M steps.

Usage: python3 -I minphase.py <q> <root-or-start> <B> [out.json]
"""
from __future__ import annotations

import json
import sys
from array import array


def T(q: int, x: int) -> int:
    return (q * x + 1) >> 1 if x & 1 else x >> 1


def orbit_dict(q: int, a: int, root_only: bool, limit: int) -> tuple[dict[int, tuple[int, int]], float]:
    """Points of the reference orbit -> (step i, odd count o_i); and K(a) (prefix score, upper-ish)."""
    if root_only:
        return {a: (0, 0)}, float(a)
    d: dict[int, tuple[int, int]] = {}
    x, i, o = a, 0, 0
    score = float(a)
    while x <= limit * 1000:
        d.setdefault(x, (i, o))
        if x & 1:
            score *= (q * x + 1) / (q * x)
            o += 1
        x = T(q, x)
        i += 1
    return d, score


def build(q: int, a: int, B: int, root_only: bool, limit: int, cap: int) -> tuple[array, array, dict, float]:
    """For n <= B: (b, c) offset and 2-exponent relative to the reference, or sentinel."""
    orb, Ka = orbit_dict(q, a, root_only, limit)
    NONE = -(10**9)
    bb = array("i", [NONE]) * (B + 1)
    cc = array("i", [0]) * (B + 1)
    for n in range(1, B + 1):
        x, j, o = n, 0, 0
        res_b, res_c = NONE, 0
        while True:
            hit = orb.get(x)
            if hit is not None:
                res_b, res_c = hit[1] - o, j - hit[0]
                break
            if x < n:
                if bb[x] != NONE:
                    res_b, res_c = bb[x] - o, cc[x] + j
                break
            if j >= cap or x > limit or (x == 1 and n == 1):
                break
            if x & 1:
                o += 1
            x = T(q, x)
            j += 1
        bb[n] = res_b
        cc[n] = res_c
    return bb, cc, orb, Ka


def v2(x: int) -> int:
    return (x & -x).bit_length() - 1


def syr(q: int, x: int) -> tuple[int, int]:
    y = q * x + 1
    e = v2(y)
    return y >> e, e


def lpe(q: int, y: int) -> int | None:
    """Least e >= 1 with an odd unit parent u, (q u + 1) = 2^e y; None if none exists (e <= 2q^2)."""
    for e in range(1, 2 * q * q + 2):
        P = (y << e) - 1
        if P % q == 0 and (P // q) % q != 0:
            return e
    return None


def first_nonunit(q: int, y: int, steps: int = 400) -> tuple[int, int]:
    """(h, e): number of initial Syracuse exponent-1 steps of odd y, and the first exponent > 1."""
    x = y
    for h in range(steps):
        x2, e = syr(q, x)
        if e > 1:
            return h, e
        x = x2
    return -1, -1


def place(q: int, n: int, orb: dict, root_only: bool, limit: int, cap: int = 100000) -> tuple[int, int] | None:
    """(b, c) of an arbitrary n by direct iteration (for n > B)."""
    x, j, o = n, 0, 0
    while j < cap and x <= limit * 10**6:
        hit = orb.get(x)
        if hit is not None:
            return hit[1] - o, j - hit[0]
        if x & 1:
            o += 1
        x = T(q, x)
        j += 1
    return None


def merge_index(q: int, u: int, v: int, cap: int = 100000) -> tuple[int, int, int] | None:
    """First j with T^j u = T^j v, with both odd counts at j."""
    ou = ov = 0
    for j in range(cap):
        if u == v:
            return j, ou, ov
        if u & 1:
            ou += 1
        if v & 1:
            ov += 1
        u, v = T(q, u), T(q, v)
    return None


def analyse(q: int, a: int, B: int, root_only: bool) -> dict:
    limit = 10**18
    cap = 20000 if root_only else 600
    bb, cc, orb, Ka = build(q, a, B, root_only, limit, cap)
    NONE = -(10**9)
    best: dict[int, int] = {}
    mins: dict[int, list[int]] = {}
    for n in range(1, B + 1):
        b = bb[n]
        if b == NONE or n % q == 0:
            continue
        c = cc[n]
        cur = best.get(b)
        if cur is None or c < cur:
            best[b], mins[b] = c, [n]
        elif c == cur:
            mins[b].append(n)
    # all odd points (units or not) at the exact minimum unit score (anton n-c5ed12340f tie test)
    allpts: dict[int, list[int]] = {}
    for n in range(1, B + 1, 2):
        b = bb[n]
        if b != NONE and best.get(b) == cc[n]:
            allpts.setdefault(b, []).append(n)
    # certification: K(a) q^b 2^c <= B  (K >= start; all n <= B enumerated)
    cert = {}
    for b, c in best.items():
        if root_only:
            ok = a * 2**c <= B * 3 ** (-b) if b <= 0 else a * 3**b * 2**c <= B
        else:
            import math

            ok = math.log(Ka * 1.001) + b * math.log(q) + c * math.log(2) <= math.log(B)
        cert[b] = ok
    bs = sorted(b for b in best if cert[b])
    # maximal run of consecutive certified offsets
    rows = []
    for b in bs:
        if (b + 1) in cert and cert[b + 1]:
            d = best[b] - best[b + 1]
            rows.append((b, d))
    out: dict = {"q": q, "ref": a, "root_only": root_only, "B": B, "Ka": Ka,
                 "levels_certified": len(bs), "offset_range": [bs[0], bs[-1]] if bs else None,
                 "transitions": len(rows)}
    dhist: dict[int, int] = {}
    viol: dict[str, list] = {"lean_e_le_d": [], "lean_d_le_lpe": [], "d_range_1_4": [], "even_min": [],
                             "claim1_d_le_3": [], "claim2_d3_next_7mod9": [], "claim3_first_gap_2": [],
                             "sub_K2y1": [], "sub_unit_4y1": [], "broken_d_le_2": []}
    d3 = []
    dd = dict(rows)
    EDGE = -4 if root_only else 10**9  # root mode: offsets b > EDGE are within 3 odd steps of the root
    edge_rows = [(b, d) for b, d in rows if b > EDGE]
    rows = [(b, d) for b, d in rows if b <= EDGE]
    out["root_edge_transitions_excluded"] = edge_rows
    ehist: dict[int, int] = {}
    for b in bs:
        if b <= EDGE:
            for m in mins[b]:
                if m & 1:
                    e = syr(q, m)[1]
                    ehist[e] = ehist.get(e, 0) + 1
    out["e_hist_at_minima"] = dict(sorted(ehist.items()))
    for b, d in rows:
        dhist[d] = dhist.get(d, 0) + 1
        xs, ys = mins[b], mins[b + 1]
        for x in xs:
            if x % 2 == 0:
                viol["even_min"].append(x)
            e = syr(q, x)[1]
            if not (e <= d):
                viol["lean_e_le_d"].append((b, x, e, d))
        for y in ys:
            L = lpe(q, y)
            if L is not None and not (d <= L):
                viol["lean_d_le_lpe"].append((b, y, d, L))
        if not (1 <= d <= 4):
            viol["d_range_1_4"].append((b, d, xs[:2], ys[:2]))
        if d > 3:
            viol["claim1_d_le_3"].append((b, d, xs[:3], ys[:3]))
        if d > 2:
            viol["broken_d_le_2"].append((b, d, xs[:3], ys[:3]))
        if d == 3:
            if any(y % 9 != 7 for y in ys):
                viol["claim2_d3_next_7mod9"].append((b, [(y, y % 9) for y in ys]))
            d3.append({"offset": b, "d_prev": dd.get(b - 1), "d": d, "d_next": dd.get(b + 1),
                       "prev_min_mod9": [m % 9 for m in mins.get(b - 1, [])] if cert.get(b - 1) else None,
                       "x_mod9": [m % 9 for m in xs], "y_mod9": [m % 9 for m in ys],
                       "next_min_mod9": [m % 9 for m in mins.get(b + 2, [])] if cert.get(b + 2) else None,
                       "x": xs[:3], "y": ys[:3]})
    # claim 3 and sub-claims on every certified minimum
    c3 = {"tested": 0, "by_h_e": {}}
    for b in [b for b in bs if b <= EDGE]:
        for y in mins[b]:
            if y % 2 == 0:
                continue
            if q == 3 and y % 3 == 2:
                h, e = first_nonunit(q, y)
                c3["tested"] += 1
                key = f"h{min(h, 9)}_e{e}"
                c3["by_h_e"][key] = c3["by_h_e"].get(key, 0) + 1
                if e != 2:
                    viol["claim3_first_gap_2"].append((b, y, h, e))
                else:
                    p = place(q, 2 * y + 1, orb, root_only, limit)
                    if p != (b, best[b] + 1):
                        viol["sub_K2y1"].append((b, y, p))
                if y % 9 == 5:
                    u = (4 * y + 1) // 3
                    if (4 * y + 1) % 3 or u % 3 == 0:
                        viol["sub_unit_4y1"].append((b, y))
            elif q != 3 and y % 3 == 2:  # literal restatement for controls
                h, e = first_nonunit(q, y)
                c3["tested"] += 1
                key = f"h{min(h, 9)}_e{e}"
                c3["by_h_e"][key] = c3["by_h_e"].get(key, 0) + 1
                if e != 2:
                    viol["claim3_first_gap_2"].append((b, y, h, e))
    # ties and merge indices
    ties = []
    for b in [b for b in bs if b <= EDGE]:
        ms = [m for m in mins[b] if m % 2 == 1]
        if len(ms) >= 2:
            mi = []
            for k in range(1, len(ms)):
                mi.append(merge_index(q, ms[0], ms[k]))
            ties.append({"offset": b, "c": best[b], "minima": ms, "mod9": [m % 9 for m in ms],
                         "merge_j_ou_ov": mi})
    out["d_hist"] = dict(sorted(dhist.items()))
    out["best"] = {b: best[b] for b in bs}
    out["mins"] = {b: mins[b] for b in bs}
    out["allpts"] = {b: allpts.get(b, []) for b in bs}
    out["edge"] = EDGE
    out["claim3"] = c3
    out["violations"] = {k: {"count": len(v), "first": v[:5]} for k, v in viol.items()}
    out["d3"] = d3
    out["ties"] = ties
    if not root_only:
        out["next_mod_q2_at_d3"] = {}
        for r in d3:
            for y in r["y"]:
                key = str(y % (q * q))
                out["next_mod_q2_at_d3"][key] = out["next_mod_q2_at_d3"].get(key, 0) + 1
    return out


def main() -> None:
    q, a, B = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    root_only = q == 3
    res = analyse(q, a, B, root_only)
    path = sys.argv[4] if len(sys.argv) > 4 else None
    if path:
        with open(path, "w") as f:
            json.dump(res, f, indent=1, default=str)
    brief = {k: res[k] for k in ("q", "ref", "B", "levels_certified", "offset_range", "transitions", "d_hist")}
    print(json.dumps(brief))
    print("claim3", json.dumps(res["claim3"]), "e_at_minima", res["e_hist_at_minima"])
    for k, v in res["violations"].items():
        print(f"  {k:24s} {v['count']:6d}  {str(v['first'][:2])[:200]}")
    print("d3 cases", len(res["d3"]), "ties", len(res["ties"]))


if __name__ == "__main__":
    main()
