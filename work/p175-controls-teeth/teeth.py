#!/usr/bin/env python3 -I
"""Backlog #175 (Pandoro260): divergence-side controls for the harmonic criterion. Stdlib, exact integers.

Line x_t = 991 + 1458 t (t > 0); for a label P (= "reaches 1" in the world W) a forward failure is
P(x_t) and not P(9 x_t), a reverse failure the opposite; "cut" drops t mod 256 in {179, 223}
(the two cuts in PowerCycleHarmonic.miss).  T = accelerated 3x+1: n/2, (3n+1)/2.

Worlds (each changes T only on a planted set S_W; NR_W(n) <=> the T-orbit of n meets the change set C_W):
  ray5     T(5*2^a) := 5*2^(a+1), a >= 0        C = {5*2^a}      (Pandoro258, n-a91c2e2f19)
  ray20    T(20*2^a) := 20*2^(a+1), a >= 0      C = {20*2^a}     (only even points changed; odd law everywhere)
  swap     planted odd orbit y_{k+1} = (3y_k+1)/2 if y_k = 3 mod 4, (3y_k-1)/2 if y_k = 1 mod 4,
           y_0 = Y0; C = {y_k : y_k = 1 mod 4} (odd law changed only in the sign of the 1; even law
           and the growth cap (3n+1)/2 everywhere)
  plant5   T(5) := 10 (one-point plant, cycle {5,10}; Dingus76's P_5), C = {5}
  planted3 T(n) := 2n when 3 | n                 C = 3Z (NR = 3Z)
  planted3pow T(3^j) := 3^(j+1), j >= 2          C = {3^j, j >= 2}

Sections: A label identities (direct simulation of each map vs the "meets C" rule); B failure counts on
the line; C law/invariance/cap bookkeeping; D colour densities and the entry nodes of the swap points.
Usage: python3 -I teeth.py [TMAX] [Y0]
"""

import sys
from array import array

TMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
Y0 = int(sys.argv[2]) if len(sys.argv) > 2 else 7
L = 1 << 21


def T(n: int) -> int:
    return n >> 1 if n & 1 == 0 else (3 * n + 1) >> 1


def on_ray(n: int, m: int) -> bool:
    if n % m:
        return False
    q = n // m
    return q & (q - 1) == 0


def swap_orbit(y0: int, bound: int) -> list[int]:
    ys = [y0]
    while ys[-1] < bound:
        y = ys[-1]
        ys.append((3 * y + 1) // 2 if y % 4 == 3 else (3 * y - 1) // 2)
    return ys


YS = swap_orbit(Y0, 1 << 200)
VSET = {y for y in YS if y % 4 == 1}
POW3 = {3**j for j in range(2, 130)}

WORLDS = ["ray5", "ray20", "swap", "plant5", "planted3", "planted3pow"]


def in_C(n: int) -> int:
    """bitmask over WORLDS: is n in the change set C_W"""
    b = 0
    if on_ray(n, 5):
        b |= 1
    if on_ray(n, 20):
        b |= 2
    if n in VSET:
        b |= 4
    if n == 5:
        b |= 8
    if n % 3 == 0:
        b |= 16
    if n in POW3:
        b |= 32
    return b


# cache: mask[n] = worlds in which the T-orbit of n meets C_W
mask = array("B", [0]) * L
for v in range(1, L):
    acc = in_C(v)
    n = v
    if v > 2:
        while True:
            n = T(n)
            if n < v:
                acc |= mask[n]
                break
            acc |= in_C(n)
    mask[v] = acc


def nr(n: int) -> int:
    acc = 0
    while n >= L:
        acc |= in_C(n)
        n = T(n)
    return acc | mask[n]


def TW(w: str, n: int) -> int:
    if w == "ray5" and on_ray(n, 5):
        return 2 * n
    if w == "ray20" and on_ray(n, 20):
        return 2 * n
    if w == "swap" and n in VSET:
        return (3 * n - 1) // 2
    if w == "plant5" and n == 5:
        return 10
    if w == "planted3" and n % 3 == 0:
        return 2 * n
    if w == "planted3pow" and n in POW3:
        return 3 * n
    return T(n)


def simulate(w: str, n: int, steps: int = 3000) -> int:
    """1 if the T_W orbit is caught (on the planted escape / cycle), 0 if it reaches 1"""
    seen: set[int] = set()
    for _ in range(steps):
        if n == 1:
            return 0
        if w in ("ray5", "ray20") and on_ray(n, 5 if w == "ray5" else 20):
            return 1
        if w == "swap" and n in set(YS):
            return 1
        if w == "plant5" and n in (5, 10):
            return 1
        if w == "planted3" and n % 3 == 0:
            return 1
        if w == "planted3pow" and n in POW3:
            return 1
        if n in seen:
            raise RuntimeError("unexpected cycle")
        seen.add(n)
        n = TW(w, n)
    raise RuntimeError("no decision")


def section_A() -> None:
    print("== A. label identities: direct simulation of T_W vs 'T-orbit meets C_W'")
    ysset = set(YS)
    for i, w in enumerate(WORLDS):
        bad = 0
        tested = 0
        sample = list(range(1, 1 << 14)) + [991 + 1458 * t for t in range(1, 1001)]
        sample += [9 * (991 + 1458 * t) for t in range(1, 1001)]
        for n in sample:
            if w == "swap" and n in ysset and n not in VSET:
                pass  # planted odd points with T_W = T: caught by definition of the simulation
            s = simulate(w, n)
            if s != (nr(n) >> i) & 1:
                # a start on the planted orbit before its first changed point is caught in T_W too
                if not (w == "swap" and n in ysset):
                    bad += 1
            tested += 1
        print("  %-12s tested %6d  mismatches %d" % (w, tested, bad))
    same = sum(1 for n in range(1, L) if ((mask[n] >> 0) & 1) != ((mask[n] >> 3) & 1))
    print("  ray5 label vs plant5 label on 1 <= n < 2^21: %d differences" % same)


def section_B() -> None:
    k = len(WORLDS)
    print(
        "\n== B. failures on x_t = 991+1458t, 0 < t <= %d (swap: Y0 = %d)" % (TMAX, Y0)
    )
    fwd = [0] * k
    rev = [0] * k
    fwdc = [0] * k
    revc = [0] * k
    sf = [0.0] * k
    blocks: dict[int, list[int]] = {}
    for t in range(1, TMAX + 1):
        x = 991 + 1458 * t
        a = nr(x)
        b = nr(9 * x)
        j = t.bit_length() - 1
        blk = blocks.setdefault(j, [0] + [0] * (2 * k))
        blk[0] += 1
        d = a ^ b
        if not d:
            continue
        cut = t % 256 in (179, 223)
        for i in range(k):
            if d >> i & 1:
                if b >> i & 1:
                    fwd[i] += 1
                    blk[1 + 2 * i] += 1
                    if not cut:
                        fwdc[i] += 1
                else:
                    rev[i] += 1
                    blk[2 + 2 * i] += 1
                    if not cut:
                        revc[i] += 1
                sf[i] += 1.0 / t
    print("  world        fwd     rev  fwd(cut) rev(cut)  sum 1/t (both)")
    for i, w in enumerate(WORLDS):
        print(
            "  %-11s %6d  %6d  %6d  %6d   %.3f"
            % (w, fwd[i], rev[i], fwdc[i], revc[i], sf[i])
        )
    print("  dyadic block shares (fwd+rev)/#t, t in [2^j, 2^(j+1)):")
    print("   j    " + "  ".join("%-9s" % w[:9] for w in WORLDS))
    for j in sorted(blocks):
        blk = blocks[j]
        if blk[0] >= 1024:
            print(
                "   %2d   " % j
                + "  ".join(
                    "%-9.4f" % ((blk[1 + 2 * i] + blk[2 + 2 * i]) / blk[0])
                    for i in range(k)
                )
            )


def section_C() -> None:
    print(
        "\n== C. where T_W differs from T, invariance of the label under T, growth cap"
    )
    print(
        "  swap orbit: y_0..y_11 =",
        YS[:12],
        "; changed points below 2^64:",
        sum(1 for v in VSET if v < 1 << 64),
    )
    print("  swap changed points (first 12):", sorted(VSET)[:12])
    for i, w in enumerate(WORLDS):
        diff_odd = diff_even = cap = noninv = 0
        for n in range(1, L):
            tw = TW(w, n)
            if tw != T(n):
                if n & 1:
                    diff_odd += 1
                else:
                    diff_even += 1
                if 2 * tw > 3 * n + 1:
                    cap += 1
            p = (mask[n] >> i) & 1
            q = (nr(T(n)) >> i) & 1
            if p != q:
                noninv += 1
        print(
            "  %-11s n < 2^21: T_W != T at %6d odd, %6d even n; above cap (3n+1)/2: %6d; T-invariance fails at %6d n"
            % (w, diff_odd, diff_even, cap, noninv)
        )


def section_D() -> None:
    print("\n== D. colour densities (share of NR among 1 <= n < 2^j) and entry nodes")
    for j in (12, 15, 18, 21):
        N = 1 << j
        cnt = [0] * len(WORLDS)
        for n in range(1, N):
            m = mask[n]
            for i in range(len(WORLDS)):
                cnt[i] += (m >> i) & 1
        print(
            "  j=%2d  " % j
            + "  ".join("%s %.4f" % (w, c / N) for w, c in zip(WORLDS, cnt))
        )

    def last_odd(n: int) -> int:
        lo = n if n & 1 else 0
        while n != 1:
            n = T(n)
            if n & 1 and n != 1:
                lo = n
        return lo

    vs = sorted(VSET)
    ent: dict[int, int] = {}
    for v in vs:
        e = last_odd(v)
        ent[e] = ent.get(e, 0) + 1
    print(
        "  swap: last odd point of the T-orbit (entry into the powers of 2) of all %d changed points below 2^200:"
        % len(vs),
        ent,
    )
    hit85 = sum(1 for v in vs if 85 in orbit_set(v))
    hit21 = sum(1 for v in vs if 21 in orbit_set(v))
    print(
        "  swap: changed points with 21 in their T-orbit: %d (Pred(21) inside the reaching colour needs 0 for ALL of V)"
        % hit21
    )
    print(
        "  swap: of these, %d have 85 in their T-orbit (Pred(85) inside the reaching colour needs 0)"
        % hit85
    )


def orbit_set(n: int) -> set[int]:
    s = {n}
    while n != 1:
        n = T(n)
        s.add(n)
    return s


if __name__ == "__main__":
    section_A()
    section_B()
    section_C()
    section_D()


def section_E() -> None:
    """mutants the checks must reject, and the ray20 / ray5 difference set"""
    print(
        "\n== E. negative controls (mutated worlds) and the ray20 vs ray5 difference set"
    )
    diff = [n for n in range(1, L) if (mask[n] & 1) != ((mask[n] >> 1) & 1)]
    expected = {5, 10} | {3 << a for a in range(0, 21) if (3 << a) < L}
    print(
        "  ray5 vs ray20 labels differ at %d n < 2^21; equal to {5,10} u {3*2^a}: %s"
        % (len(diff), set(diff) == expected)
    )

    # mutant 1: the ray at 5 with 5 itself left alone (T(5*2^a) := 5*2^(a+1) only for a >= 1)
    def nr_m1(n: int) -> int:
        while n != 1:
            if n % 10 == 0 and on_ray(n, 5):
                return 1
            n = T(n)
        return 0

    d1 = [n for n in range(1, 1 << 12) if nr_m1(n) != (mask[n] & 1)]
    print(
        "  mutant 1 (5 not planted): label differs from ray5/plant5 at %d n < 2^12, first %s"
        % (len(d1), d1[:5])
    )

    # mutant 2: ray at 6 (base divisible by 3: the Lean density theorem has no target)
    def nr_m2(n: int) -> int:
        while n != 1:
            if on_ray(n, 6):
                return 1
            n = T(n)
        return 0

    f2 = sum(
        1
        for t in range(1, 20001)
        if nr_m2(991 + 1458 * t) != nr_m2(9 * (991 + 1458 * t))
    )
    share = sum(nr_m2(n) for n in range(1, 1 << 16)) / (1 << 16)
    print(
        "  mutant 2 (ray at 6): failures on the line, t <= 20000: %d; escaping share below 2^16: %.5f"
        % (f2, share)
    )


if __name__ == "__main__":
    section_E()
