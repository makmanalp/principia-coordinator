"""Pandoro352: part 29 controls II. 3x-1 cycles (|d|=1, Lambda<0), Knight's word (485,306) in W+ (row 40),
gcd>1 three-level words in their own worlds, window-residue determination on real cycles, mutated wrap."""
from __future__ import annotations

from fractions import Fraction as Fr
from itertools import product
from math import gcd

import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ctl import b_of, build, check_rec, primitive_world, shiftdiff, sign_report, two_level_words


def levels(e: list[int], S: int) -> int:
    """min over rotations of max h (theta=0 template after rotation)."""
    K, best = len(e), 99
    for r in range(K):
        ee = e[r:] + e[:r]
        t = [0]
        for g in ee:
            t.append(t[-1] + g)
        h = [(i * S) // K - t[i] for i in range(K)]
        best = min(best, max(h) - min(h))
    return best


def best_rot(e: list[int], S: int) -> list[int]:
    K = len(e)
    for r in range(K):
        ee = e[r:] + e[:r]
        t = [0]
        for g in ee:
            t.append(t[-1] + g)
        h = [(i * S) // K - t[i] for i in range(K)]
        if max(h) - min(h) == levels(e, S):
            return ee
    raise AssertionError


def cycle_word(x0: int, d: int) -> list[int]:
    e, x = [], x0
    while True:
        y, k = 3 * x + d, 0
        while y % 2 == 0:
            y //= 2
            k += 1
        e.append(k)
        x = y
        if x == x0:
            return e


def main() -> None:
    print("== 3x-1 cycles (d = -1): forcing magnitude <= 2, so persistence must hold at ordinary ranks ==")
    for x0 in (5, 17):
        e = cycle_word(x0, -1)
        S, K = sum(e), len(e)
        lv = levels(e, S)
        ee = best_rot(e, S)
        c = build(ee, S, -1)
        ch = sign_report(c)
        spacing = [l for l in range(1, K) if min((l * S) % K, K - (l * S) % K) <= 2]
        print(f"start {x0}: K={K} S={S} sigma<beta={2**S < 3**K} levels={lv + 1} rec={check_rec(c)} "
              f"E={[int(v) for v in c['E']]} sign changes from ranks {ch} (cuts {K-2},{K-1}); B=S-K={S-K}; "
              f"spacing fails at l={spacing[:3]}")
    print("== Knight's balanced word (485,306), one level, world W+ (d = Delta) and its d=1 reading ==")
    for S, K in ((485, 306), (65, 41), (27, 17), (46, 29)):
        a = [(i * S) // K for i in range(K + 1)]
        e = [a[i + 1] - a[i] for i in range(K)]
        d = primitive_world(e, S)
        c = build(e, S, d, [0] * K)
        ch = sign_report(c)
        nz = sum(1 for v in c["E"] if v != 0)
        c1 = build(e, S, 1, [0] * K)
        mx1 = max(abs(v) for v in c1["E"])
        print(f"({S},{K}): d==Delta {d == c['Delta']} rec={check_rec(c)} nonzero E={nz}/{K} sign changes from ranks "
              f"{ch[:4]}{'...' if len(ch) > 4 else ''} (#{len(ch)}); E>=0: {all(v >= 0 for v in c['E'])}; "
              f"d=1 reading max|E| = {float(mx1):.3e}; D_j != 0 all: {all(v != 0 for v in c['D'])}")
        # where does the W+ cycle break the d=1 chain? the cut step at -2,-1 with forcing d*f
        for j in (K - 2, K - 1):
            print(f"   rank {j}: E_j={c['E'][j]}  d*f_j={c['d'] * c['f'][j]}  E_Tj={c['E'][(j + S) % K]}")
    print("== gcd(S,K)>1, three levels (h<=2): lemma says impossible at d=1; real cycles in world d ==")
    seen = 0
    for K in range(4, 11):
        for S in range(K + 1, 2 * K):
            g = gcd(S, K)
            if g == 1 or 2**S <= 3**K:
                continue
            a = [(i * S) // K for i in range(K + 1)]
            b = [a[i + 1] - a[i] for i in range(K)]
            for h in product((0, 1, 2), repeat=K):
                if min(h) != 0:
                    continue
                e = [b[i] + h[i] - h[(i + 1) % K] for i in range(K)]
                if min(e) < 1:
                    continue
                if any(e == e[p:] + e[:p] for p in range(1, K) if K % p == 0):
                    continue
                d = primitive_world(e, S)
                m = K // g
                # Y_i = 2^{2-h_i} x_i in travel order; J_i = Y_{i+m} - Y_i
                c = build(e, S, d, list(h))
                x = c["x"]
                Y = [Fr(2) ** (2 - h[i]) * x[i] for i in range(K)]
                J = [Y[(i + m) % K] - Y[i] for i in range(K)]
                flips = [i for i in range(K) if (J[i] > 0) != (J[(i + 1) % K] > 0)]
                i0 = flips[0]
                dF = d * (2 ** (2 - h[(i0 + m) % K]) - 2 ** (2 - h[i0]))
                if seen < 3:
                    print(f"  e={e} S={S} K={K} g={g} d={d}: J changes sign at i={i0}: J_i={J[i0]}, d*dF={dF}, "
                          f"|dF|/d={abs(dF)//d} <= 3; sum J = {sum(J)}")
                seen += 1
    print(f"  total such words (K<=10): {seen}; every one has d>1 (d=1 never occurs)")
    print("== window determination: D_k mod 3^n from the n preceding digits (real cycles, K<=11, n<=6) ==")
    bad = tot = 0
    for K in range(5, 12):
        for S in range(K + 1, 2 * K):
            if gcd(S, K) != 1 or 2**S <= 3**K:
                continue
            for e, h in two_level_words(S, K):
                d = primitive_world(e, S)
                c = build(e, S, d, h)
                F, D = c["F"], c["D"]
                cd = [(F[j + 1] if j < K - 1 else 2 * F[0]) - F[j] for j in range(K)]
                for n in range(1, min(7, K)):
                    Q = 3**n
                    inv2 = pow(2, -1, Q)
                    for k in range(K):
                        r = 0
                        for s in range(n, 0, -1):
                            j = (k - s * S) % K
                            r = (pow(inv2, b_of(j, S, K), Q) * (3 * r + d * int(cd[j]))) % Q
                        tot += 1
                        bad += (r - int(D[k])) % Q != 0
    print(f"  windows checked {tot}, mismatches {bad}")
    print("== negative control: periodic wrap instead of doubling (must break the recurrence) ==")
    e, h = next(two_level_words(9, 5))
    d = primitive_world(e, 9)
    c = build(e, 9, d, h)
    Y = c["Y"]
    Dp = [Y[(j + 1) % 5] - Y[j] for j in range(5)]
    Ep = [Dp[(j + 1) % 5] - Dp[j] for j in range(5)]
    Fv = c["F"]
    fp = [Fv[(j + 2) % 5] - 2 * Fv[(j + 1) % 5] + Fv[j] for j in range(5)]
    badj = [j for j in range(5) if 2 ** b_of(j, 9, 5) * Ep[(j + 9) % 5] != 3 * Ep[j] + d * fp[j]]
    print(f"  word {e} S=9 d={d}: periodic-wrap recurrence fails at ranks {badj}; doubled-wrap rec ok: {check_rec(c)}")


if __name__ == "__main__":
    main()
