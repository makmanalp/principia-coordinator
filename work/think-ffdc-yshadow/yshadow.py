#!/usr/bin/env python3
"""Z >= 0 on the Phi = 19 superset of Y-branch nodes (Pandoro219, part think-ffdc7cf19e65).

Stdlib only, exact Fractions/ints. Setting: jackrichardson n-62aa6338c8 section 1.
A node is (a, b) with a >= 1 an integer and b = 2^p 3^q. Put x = a - 2b/27. Let T be the
shortcut Collatz map on Q with odd denominators: T(x) = (3x+1)/2 if the numerator of x is odd,
x/2 otherwise. "x is in the -5 class" means the T-orbit of x hits -5. E, O count the even and
odd steps before the first hit, and w = O - 2E. The invariant is Phi = 2p + 3q + w = 19.
Claim: every such node has Z = 192a - 13b >= 0.

Part A brute-forces the claim from these definitions. Part B is the finite certificate
behind the paper proof (levels d = 2, 3 with periodic k-tails). Part C is the negative control.
Run: python3 -I yshadow.py
"""

from __future__ import annotations

import sys
from fractions import Fraction as Fr

CYCLE_STOP = {
    Fr(-1),
    Fr(-17),
    Fr(0),
}  # other negative cycles / fixed points (stop: not -5 class)


def T(x: Fr) -> Fr:
    return (3 * x + 1) / 2 if x.numerator % 2 else x / 2


def weight(x: Fr, cap: int = 100000) -> int | None:
    """w = O - 2E along the T-orbit of x up to the first hit of -5; None if not in the -5 class."""
    w = 0
    seen = 0
    while x != -5:
        if x >= 0 or x in CYCLE_STOP:
            return None
        if x.numerator % 2:
            w += 1
        else:
            w -= 2
        x = T(x)
        seen += 1
        if seen > cap:
            raise RuntimeError("orbit cap")
    return w


def node_from_point(x: Fr, w: int, q: int) -> tuple[int, int, int] | None:
    """(a, b, Z) for the node with point x, weight w and 3-exponent q; None if not a node."""
    twop = 19 - w - 3 * q
    if twop < 0 or twop % 2:
        return None
    p = twop // 2
    b = 2**p * 3**q
    a = x + Fr(2 * b, 27)
    if a.denominator != 1:
        return None
    a = a.numerator
    return a, b, 192 * a - 13 * b


def part_a(pmax: int, qmax: int, phi: int = 19) -> tuple[int, int, list]:
    """Brute force over (p, q, a): a ranges over 1 <= a < 13b/192 (the region Z < 0)."""
    hits, scanned, bad = 0, 0, []
    for q in range(qmax + 1):
        for p in range(pmax + 1):
            b = 2**p * 3**q
            amax = (13 * b - 1) // 192  # a <= amax  <=>  Z < 0
            for a in range(1, amax + 1):
                scanned += 1
                x = Fr(a) - Fr(2 * b, 27)
                w = weight(x)
                if w is None:
                    continue
                if 2 * p + 3 * q + w == phi:
                    hits += 1
                    bad.append((a, b, p, q, 192 * a - 13 * b))
    return scanned, hits, bad


def basin_integers(limit: int) -> dict[int, int]:
    out = {}
    for t in range(1, limit + 1):
        w = weight(Fr(-t))
        if w is not None:
            out[-t] = w
    return out


def part_b(T0: int, K: int) -> dict:
    ints = basin_integers(4 * T0)
    res: dict = {"T0": T0, "K": K}
    # Level 0 sanity: F^2 = t^2 2^w <= 25 on all basin integers up to 4*T0.
    res["L0_maxF2"] = max(Fr(t * t) * Fr(2) ** w for t, w in ints.items())
    # Tail lemma at T0: h1*h2*h3 <= 11/10 for every |t1| >= T0 (worst case k1 = k2 = 0).
    Tq = Fr(T0)
    tail = (1 + 1 / (2 * Tq)) * (1 + Fr(3) / (4 * Tq)) * (1 + Fr(9) / (8 * Tq))
    res["tail_bound"] = tail
    res["tail_ok"] = tail <= Fr(11, 10)
    minZ: dict[int, tuple | None] = {1: None, 2: None, 3: None}
    eq = {1: [], 2: [], 3: []}
    viol = []
    adm_count = {1: 0, 2: 0, 3: 0}
    period_ok = True
    for t1, wt in ints.items():
        if (
            -t1 >= T0 or t1 % 3 == 2
        ):  # need |t1| < T0 and z1 non-integral (t1 != 2 mod 3)
            continue
        z1 = Fr(2 * t1 - 1, 3)
        assert T(z1) == t1 and z1.denominator == 3
        w1 = wt + 1
        pts = [(1, z1, w1, ())]
        adm2 = {}
        adm3 = {}
        for k1 in range(K):
            y1 = z1 * 2**k1
            z2 = (2 * y1 - 1) / 3
            assert z2.denominator == 9 and T(z2) == y1
            w2 = w1 - 2 * k1 + 1
            pts.append((2, z2, w2, (k1,)))
            for k2 in range(K):
                y2 = z2 * 2**k2
                z3 = (2 * y2 - 1) / 3
                assert z3.denominator == 27 and T(z3) == y2
                w3 = w2 - 2 * k2 + 1
                pts.append((3, z3, w3, (k1, k2)))
        for d, z, w, ks in pts:
            nd = node_from_point(z, w, 3 - d)
            if d == 2:
                adm2[ks] = nd is not None
            if d == 3:
                adm3[ks] = nd is not None
            if nd is None:
                continue
            adm_count[d] += 1
            a, b, Z = nd
            if Z < 0:
                viol.append((t1, d, ks, a, b, Z))
            r = Fr(Z, b)
            cur = minZ[d]
            if cur is None or r < cur[0]:
                minZ[d] = (r, t1, ks, a, b, Z)
            if Z == 0:
                eq[d].append((t1, ks, a, b))
        # periodicity of admissibility: period 6 in k1 (level 2), 18 in k1 and k2 (level 3)
        for k1 in range(K - 6):
            if adm2[(k1,)] != adm2[(k1 + 6,)]:
                period_ok = False
        for k1 in range(K):
            for k2 in range(K):
                if k1 + 18 < K and adm3[(k1, k2)] != adm3[(k1 + 18, k2)]:
                    period_ok = False
                if k2 + 18 < K and adm3[(k1, k2)] != adm3[(k1, k2 + 18)]:
                    period_ok = False
    res.update(minZ=minZ, eq=eq, viol=viol, adm=adm_count, period_ok=period_ok)
    return res


def main() -> int:
    pmax = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    qmax = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    print(f"[A] brute force Z<0 region, p<={pmax}, q<={qmax}")
    scanned, hits, bad = part_a(pmax, qmax)
    print(f"    scanned {scanned} (a,b) with Z<0; Phi=19 hits: {hits}")
    for row in bad[:5]:
        print("    VIOLATION", row)
    print("[B] certificate, levels 1-3 (denominators 3, 9, 27)")
    res = part_b(T0=64, K=60)
    print(
        f"    level-0 max F^2 on basin integers |t|<=256: {res['L0_maxF2']} (claim <= 25)"
    )
    print(
        f"    tail h1h2h3 at T0={res['T0']}: {res['tail_bound']} = {float(res['tail_bound']):.5f} <= 1.1: {res['tail_ok']}"
    )
    print(
        f"    admissible nodes checked by level: {res['adm']}; periodicity of admissibility: {res['period_ok']}"
    )
    for d in (1, 2, 3):
        m = res["minZ"][d]
        if m:
            print(
                f"    level {d}: min Z/b = {m[0]} at t1={m[1]} ks={m[2]} (a,b,Z)=({m[3]},{m[4]},{m[5]}); Z=0 cases: {res['eq'][d][:4]}"
            )
    print(f"    violations: {len(res['viol'])}")
    for v in res["viol"][:5]:
        print("    VIOLATION", v)
    print("[C] negative control: same brute force with Phi=19 replaced by 20 and 18")
    for phi in (20, 18):
        s, h, bad = part_a(min(pmax, 10), min(qmax, 4), phi=phi)
        print(
            f"    Phi={phi}: hits with Z<0: {h}" + (f", first {bad[0]}" if bad else "")
        )
    ok = (
        hits == 0
        and not res["viol"]
        and res["tail_ok"]
        and res["period_ok"]
        and res["L0_maxF2"] <= 25
    )
    print("ALL PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
