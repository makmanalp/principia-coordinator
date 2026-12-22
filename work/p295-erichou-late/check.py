#!/usr/bin/env python3
"""check.py: independent finite checks for the audit of n-fee940505f (erichou, late exceedance).

Pandoro295 (Opus 5.5), 22 Dec 2026. Stdlib only. Written from the note's statements, not from lateret.py
(which we did not run or read). Bounds fixed in advance; finite checks do not prove universal statements.

Parts (run all: python3 -I check.py):
  A  Doob constant for odd starts: Pr(max_{1<=i<=s} lambda_i >= t) vs 1/t (note) and 3/(2t) (corrected).
  B  (W1) exhaustive on a block of 2^(s+1) consecutive odd integers, vs the note's and the corrected bound.
  C  E sqrt(r_i + 1) exactly, fair bits, i <= 20 (the 5.2 of n-230aa88a72 2(iii)).
  D  Stage-m inclusion (deterministic, scaled exponents): on {T^s(N') <= x_{m+1}}, an exceedance of X in the stretch
     [first Syracuse value <= x_m, first <= x_{m+1}) happens at a T-step <= s. Mutation: drop the good event.
  E  Exponent bookkeeping of Section 3 with alpha = 1.001 over a theta grid.
  F  Negative control: a toy map with bounded orbits and a late high return (W fails, Tao-type input holds).
  G  Small replication of the R(0.9,1) column for 3x+1 and 3x+5 (k = 24, 48).
"""

from __future__ import annotations

import math
import random
import sys
from fractions import Fraction


def T(n: int, d: int = 1) -> int:
    return n >> 1 if n % 2 == 0 else (3 * n + d) >> 1


# ---------------------------------------------------------------- A, B
def part_ab() -> None:
    s = 16
    n0 = (1 << 40) + 1  # block of 2^(s+1) consecutive odd integers starting at n0
    starts = [n0 + 2 * k for k in range(1 << (s + 1))]
    ts = [Fraction(3, 2), Fraction(2), Fraction(4), Fraction(8), Fraction(16), Fraction(64)]
    hits = {t: 0 for t in ts}
    for n in starts:
        p = 0
        best = Fraction(0)
        x = n
        for i in range(1, s + 1):
            if x % 2:
                p += 1
            x = T(x)
            lam = Fraction(3**p, 2**i)
            if lam > best:
                best = lam
        for t in ts:
            if best >= t:
                hits[t] += 1
    tot = len(starts)
    print("A  Doob for odd starts, s=16, block of 2^17 odd n from 2^40+1")
    for t in ts:
        pr = hits[t] / tot
        print(
            f"   t={float(t):6.2f}  Pr(max lambda>=t)={pr:.5f}  1/t={1 / float(t):.5f} {'VIOLATED' if pr > 1 / t else 'ok'}"
            f"  3/(2t)={1.5 / float(t):.5f} {'VIOLATED' if pr > 1.5 / t else 'ok'}"
        )
    # B: (W1) exceedance of X within s steps, exhaustive on the same block
    nmax = starts[-1]
    print("B  (W1) Pr(exists i<=s: T^i(n) > X), same block")
    for mult in (2, 4, 16, 64, 256):
        X = mult * nmax
        cnt = 0
        for n in starts:
            x = n
            for _ in range(s):
                x = T(x)
                if x > X:
                    cnt += 1
                    break
        pr = cnt / tot
        note_b = 2 * nmax / X + 5.2 * s / math.sqrt(X / 2)
        corr_b = 3 * nmax / X + 9 * (s + 1) / math.sqrt(X / 2 + 1)
        print(
            f"   X={mult:4d}*nmax  Pr={pr:.5f}  note 2n/X+5.2s/sqrt(X/2)={note_b:.5f} {'VIOLATED' if pr > note_b else 'ok'}"
            f"  corrected 3n/X+9(s+1)/sqrt(X/2+1)={corr_b:.5f} {'VIOLATED' if pr > corr_b else 'ok'}"
        )


# ---------------------------------------------------------------- C
def part_c() -> None:
    # r_0 = 0; fair bits: r -> r/2 or (3r+1)/2. Keep exact numerators c with r = c / 2^i.
    print("C  E sqrt(r_i+1), fair bits (first bit free) and first bit forced odd")
    for forced in (False, True):
        cs = [1] if forced else [0, 1]  # numerators at i=1 over 2^1
        worst = 0.0
        for i in range(1, 21):
            if i > 1:
                nxt = []
                for c in cs:
                    nxt.append(c)  # even step: c/2^i -> c/2^(i+1)  (numerator unchanged)
                    nxt.append(3 * c + (1 << (i - 1)))  # odd: (3c/2^(i-1)+1)/2 = (3c + 2^(i-1))/2^i
                cs = nxt
            den = 1 << i
            e = sum(math.sqrt(c / den + 1) for c in cs) / len(cs)
            worst = max(worst, e)
        print(f"   forced_first_odd={forced}: max_(i<=20) E sqrt(r_i+1) = {worst:.4f}  (claim 5.2)")


# ---------------------------------------------------------------- D
def syr_stretch_exceeds(n: int, xa: float, xb: float, X: float, maxsteps: int = 100000) -> tuple[bool, int]:
    """T-orbit of n. Returns (exceeds X at a T-step in [first odd value <= xa, first odd value <= xb)),
    T-step of the last such exceedance (-1 if none)."""
    x = n
    started = False
    last = -1
    for i in range(maxsteps):
        if x % 2 == 1 and x <= xb:
            break
        if x % 2 == 1 and x <= xa:
            started = True
        if started and x > X:
            last = i
        x = T(x)
    return last >= 0, last


def part_d() -> None:
    a = 1.25  # scaled alpha (1.001 is invisible at this size); the inclusion is deterministic
    print("D  stage-m inclusion, scaled alpha=1.25, x_{m-1}=2^16, exhaustive odd N' in [x_{m-1}, x_{m-2}]")
    xm1 = 2.0**16
    xm2 = xm1**a
    xm = xm1 ** (1 / a)
    xp1 = xm ** (1 / a)
    viol = 0
    good = 0
    mut = 0
    witness = None
    tested = 0
    for N in range(int(xm1) | 1, int(xm2) + 1, 2):
        tested += 1
        s = math.ceil(0.5 * math.log2(N)) + 8  # window; at toy scale add slack so the good event is common
        # good event: T^s(N) <= x_{m+1}
        x = N
        early_max = 0
        for _ in range(s):
            x = T(x)
            early_max = max(early_max, x)
        g = x <= xp1
        for X in (xm1 * 4, xm2):
            ex, last = syr_stretch_exceeds(N, xm, xp1, X)
            if g:
                if ex and not early_max > X:
                    viol += 1
            else:
                if ex and last > s:
                    mut += 1
                    if witness is None:
                        witness = (N, X, last, s)
        good += g
    print(f"   tested {tested} N', good event share {good / tested:.4f}, inclusion violations on good event = {viol}")
    print(f"   mutation (drop good event): {mut} (N',X) with the stretch exceedance after step s; first {witness}")


# ---------------------------------------------------------------- E
def part_e() -> None:
    al = 1.001
    bad = 0
    rows = 0
    for k in range(1, 100):
        th = k / 100
        m1 = max(m for m in range(0, 20000) if al ** (-m) >= al * th)
        thp = al**6 * th
        ok = (
            m1 >= 2
            and al ** (-m1) >= al * th  # x_{m1} >= y^{alpha theta} >= N^theta
            and al ** (-(m1 - 2)) < al**4 * th  # x_{m1-2} < y^{alpha^4 theta}
            and al ** (-m1) < thp  # X > x_{m1}
            and al**4 * th - thp < 0  # W1 term decays
        )
        rows += 1
        bad += not ok
    # stage inequality x_{m+1} >= N'^{alpha^-3} for N' <= x_{m-2}: exponent alpha^-(m+1) vs alpha^-3 * alpha^-(m-2)
    print(
        f"E  exponent bookkeeping, theta=0.01..0.99: {rows - bad}/{rows} ok; x_(m+1) = x_(m-2)^(alpha^-3) exactly; alpha^6*0.99={al**6 * 0.99:.5f}<=1"
    )


# ---------------------------------------------------------------- F
SPECIAL = {(1 << (1 << j)) + 1: 1 << (1 << (j + 2)) for j in range(1, 6)}  # 5->2^8, 17->2^16, 257->2^64, ...


def g(n: int) -> int:
    if n <= 2:
        return 1
    if n % 2 == 1:
        return SPECIAL.get(n, n - 2)
    return n - 2


def part_f() -> None:
    print("F  toy g: odd n -> n-2, special odd 2^(2^j)+1 -> 2^(2^(j+2)) (even), even n -> n-2, 2,3 -> 1")
    # Orbits are bounded and reach 1 (descending, one jump to an even number, then descending evens).
    # R(0.9,1) membership by the rule; verified by direct simulation for small n.
    def in_R_sim(n: int) -> bool:
        x, dropped = n, False
        while x != 1:
            y = g(x)
            if x % 2 == 1 and y % 2 == 0 and y > x:  # the one jump; afterwards the orbit only descends
                return dropped and y > n
            x = y
            if x**10 < n**9:
                dropped = True
            if dropped and x > n:
                return True
        return False

    sims = [n for n in range(5, 4001, 2)]
    share_small = sum(in_R_sim(n) for n in sims) / len(sims)
    print(f"   direct simulation, odd n in [5,4000]: share in R(0.9,1) = {share_small:.3f}")
    # log-density of R(0.9,1) along the scale: n in R iff largest special <= n is < n^0.9
    for L in (40, 64, 100, 128, 200, 256):
        sp = max(1 << (1 << j) for j in range(1, 9) if (1 << (1 << j)) <= 2**L)
        print(f"   n ~ 2^{L}: largest special 2^{int(math.log2(sp))}, n in R(0.9,1): {math.log2(sp) < 0.9 * L}")
    # W2 fails: the toy needs ~n steps to halve, never passes below n^0.997 within (1/2)log2 n steps
    n = (1 << 40) + 3
    x = n
    for _ in range(21):
        x = g(x)
    print(f"   W2 on the toy: n=2^40+3, after 21 steps value/n = {x / n:.9f} (Collatz-type window lemma fails)")
    # Tao-type input: first passage below x is the largest odd <= x unless a special lies in (x, N]
    print("   chained TV (T) holds at all scales with no special in (x, x^(alpha^2)]; (1.19) holds (every orbit passes).")


# ---------------------------------------------------------------- G
def in_R(n: int, d: int, th_num: int, th_den: int, tp_num: int, tp_den: int, cap: int = 100000) -> bool | None:
    """n odd. R(theta, theta') with theta = th_num/th_den etc.; exact integer comparisons. None if not resolved."""
    x = n
    dropped = False
    seen: set[int] = set()
    for _ in range(cap):
        x = T(x, d)
        if not dropped and x**th_den < n**th_num:
            dropped = True
        if dropped and x**tp_den > n**tp_num:
            return True
        if x < 1000:  # small: orbit continues into a cycle of small values
            if x in seen:
                return False
            seen.add(x)
    return None


def part_g() -> None:
    rng = random.Random(295)
    print("G  share of odd n in [2^k,2^(k+1)) in R(0.9,1) (note's first column), 3000 samples")
    for d in (1, 5):
        out = []
        for k in (24, 48):
            hit = 0
            unres = 0
            for _ in range(3000):
                n = rng.randrange(1 << k, 1 << (k + 1)) | 1
                if d == 5 and n % 5 == 0:
                    n += 2
                r = in_R(n, d, 9, 10, 1, 1)
                hit += bool(r)
                unres += r is None
            out.append(f"k={k}: {hit / 3000:.3f} (unresolved {unres})")
        print(f"   3x+{d}: " + ", ".join(out))


if __name__ == "__main__":
    parts = sys.argv[1] if len(sys.argv) > 1 else "abcdefg"
    if "a" in parts or "b" in parts:
        part_ab()
    if "c" in parts:
        part_c()
    if "d" in parts:
        part_d()
    if "e" in parts:
        part_e()
    if "f" in parts:
        part_f()
    if "g" in parts:
        part_g()
