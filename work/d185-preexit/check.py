"""Exact-integer checks for the pre-exit sharpening (Dingus185, part think-426fe6f2951d).

stdlib only; run: python3 -I check.py   (about a minute)
T is the shortcut map T(x) = x/2 (x even), (3x+1)/2 (x odd), on all integers.
"""
from __future__ import annotations

import math
import random
from fractions import Fraction

A = math.log2(3)


def T(x: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def pv(x: int, n: int) -> list[int]:
    out = []
    for _ in range(n):
        out.append(x & 1)
        x = T(x)
    return out


# ---------------------------------------------------------------- check 1
def injection(J: int, d: int, v: int, j1: int, kappa: int, rule: str = "first") -> tuple[int, int, bool, tuple | None]:
    """Middle-segment map on V-words of length J, X defined by V = 3^d (X - v) - 1 mod 2^J.

    Returns (#domain, #distinct images, weight law ok, collision witness)."""
    mod = 1 << J
    inv = pow(3, -d, mod)
    seen: dict[tuple[int, ...], int] = {}
    dom = 0
    wt_ok = True
    witness = None
    for V in range(mod):
        X = ((V + 1) * inv + v) % mod
        a, b = pv(V, J), pv(X, J)
        hits = []
        diff = 0
        for j in range(j1, J):
            diff += b[j] - a[j]
            if diff == kappa:
                hits.append(j + 1)
                if rule == "first":
                    break
        if not hits:
            continue
        j2 = hits[0] if rule == "first" else hits[-1]
        dom += 1
        img = tuple(a[:j1] + b[j1:j2] + a[j2:])
        if sum(img) != sum(a) + kappa:
            wt_ok = False
        if img in seen and witness is None:
            witness = (seen[img], V, img)
        seen.setdefault(img, V)
    return dom, len(seen), wt_ok, witness


def check1() -> None:
    bad = 0
    cases = 0
    for J in (8, 10, 12):
        for d in (1, 2, 5):
            for v in (-1, 0, 2, -3, 7):
                for j1 in range(0, J - 1, 2 if J > 8 else 1):
                    for kappa in (1, 2, 3):
                        dom, im, ok, wit = injection(J, d, v, j1, kappa)
                        cases += 1
                        if dom != im or not ok:
                            bad += 1
                            print("  FAIL", J, d, v, j1, kappa, wit)
    print(f"check1 middle-segment injection (first passage): {cases} cases, failures {bad}")
    # negative control: last passage instead of first passage is not injective
    dom, im, ok, wit = injection(8, 1, -1, 2, 1, rule="last")
    print(f"  control (last-passage rule, J=8,d=1,v=-1,j1=2,kappa=1): domain {dom}, images {im}, witness V={wit[:2] if wit else None}")


# ---------------------------------------------------------------- check 2
def grid_w(h: int, J: int, rng: random.Random) -> int:
    # 243*2^J <= w < 486*2^J and 2^h w = 17 mod 243
    r = (17 * pow(2, -h, 243)) % 243
    z = rng.randrange(1 << J)
    return 243 * (1 << J) + ((r - 243 * (1 << J)) % 243) + 243 * z


def check2(h: int, samples: int, seed: int) -> None:
    rng = random.Random(seed)
    J = 4 * h
    m = math.ceil((J - math.log2(243 / 64) - (A - 1) * h - 1) / A)
    live = 0
    worst_q = 0.0
    forms_ok = True
    live_ok = True
    for _ in range(samples):
        w = grid_w(h, J, rng)
        k, rem = divmod((1 << h) * w - 17, 243)
        assert rem == 0 and 243 * (1 << J) <= w < 486 * (1 << J)
        B = 10 + 144 * k
        n = 4 * B - 1
        V = 3 ** (h + 2) * w - 1
        # pre-V forms of the upper arm
        x = 9 * B - 1
        forms_ok &= 3 * x == (1 << (h + 4)) * w - 5
        x = T(x)
        forms_ok &= x == (1 << (h + 3)) * w - 2
        x = T(x)
        for c in range(h + 3):
            forms_ok &= x == 3 ** c * (1 << (h + 2 - c)) * w - 1
            if c < h + 2:
                x = T(x)
        forms_ok &= x == V and T(T(n)) == 9 * B - 1
        # Live: orbit of n stays >= n for bitlength(n) steps
        y, is_live = n, True
        for _ in range(n.bit_length()):
            y = T(y)
            if y < n:
                is_live = False
                break
        vs = [V]
        for _ in range(J):
            vs.append(T(vs[-1]))
        sV = [0]
        for j in range(J):
            sV.append(sV[-1] + (vs[j] & 1))
        if is_live:
            live += 1
            live_ok &= sV[J] >= m and min(vs) >= n
        # q versus heights for a random donor
        b = rng.randrange(0, h - 18)
        u = rng.randrange(-3, 4)
        z = (1 << b) * w + u
        t, uu = 0, u
        for _ in range(b):
            t += uu & 1
            uu = T(uu)
            z = T(z)
        assert z == 3 ** t * w + uu
        d = h + 2 - t
        X, sX = z, 0
        for j in range(J + 1):
            q = d + sV[j] - sX
            ratio = math.log(Fraction(vs[j], X)) / math.log(3)
            worst_q = max(worst_q, abs(ratio - q))
            sX += X & 1
            X = T(X)
    print(f"check2 h={h} J={J}: {samples} grid samples, pre-V forms ok={forms_ok}, live {live}, "
          f"live facts (S_J>=m, V_j>=n) ok={live_ok}, max |log3(V_j/X_j) - q_j| = {worst_q:.2e}")
    # negative control: donor outside the range (b = h+2, u = -1) is P_0 itself
    w = grid_w(h, J, rng)
    print("  control b=h+2,u=-1: donor equals pre-V state P_0:", (1 << (h + 2)) * w - 1 == T(T(9 * (10 + 144 * (((1 << h) * w - 17) // 243)) - 1)))


# ---------------------------------------------------------------- check 3
def check3(C: int, mmax: int) -> None:
    members = []
    p3, Q = 1, 0  # 3^Q
    for M in range(1, mmax + 1):
        p2 = 1 << M
        while p3 * 3 <= p2:
            p3 *= 3
            Q += 1
        best = min(abs(p2 - p3), abs(3 * p3 - p2))
        if best <= M ** C:
            members.append(M)
    print(f"check3 B_C for C={C}: members in [1,{mmax}] end at M={members[-1]} (count {len(members)}); "
          f"none in ({members[-1]},{mmax}]")
    th = Fraction(math.log(2) / math.log(3)).limit_denominator(10**15)
    c0 = min((abs(q * math.log(2) / math.log(3) - round(q * math.log(2) / math.log(3))), q) for q in range(1, 700))
    print(f"  min_(q<700) |q*log3(2) - p| = {c0[0]:.6f} at q={c0[1]}")


# ---------------------------------------------------------------- check 4
def check4(C: int, top: int) -> None:
    """Thresholds used for the M^C versions of Lemmas N and S (exact integers, range [2, top))."""
    q0 = max(q for q in range(2, top) if 2**q <= (2 * q) ** C) + 1
    s0 = max(M for M in range(2, top) if 4 * M ** (C + 1) > 2**M) + 1
    g0 = max(M for M in range(2, top) if 2**M <= 84 * 10**17 * M**C) + 1
    print(f"check4 C={C}, range [2,{top}): 2^q > (2q)^C from q={q0}; 4M^(C+1) <= 2^M from M={s0}; "
          f"2^M > 8.4e18*M^C from M={g0}")


if __name__ == "__main__":
    check1()
    check2(24, 300, 1)
    check2(40, 300, 2)
    check3(2, 4000)
    check3(52, 6000)
    check4(52, 3000)
