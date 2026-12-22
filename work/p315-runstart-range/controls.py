"""Controls for Prompt 13 (Pandoro315). Stdlib only, exact integers + Decimal logs.

A. Cycles of T_d(x) = x/2 | (3x+d)/2 (d odd, 3 does not divide d), found by brute force.
   For each: (R) Lam < sum_j d/a_j  (the d-scaled run-start bound), slack, and the three
   integer steps in d = 1 form, read in units y = x/d:
     (I1) y_j >= 2^k_j - 1  (run start of a k-run),  (L20) y_{j+1} < y_j^delta,
     world form (I1d) a_j >= 2^k_j - d (always true).
B. Rational laps of the ordinary map with prescribed m (balanced runs) on small shapes:
   y_min * Lam / m, showing (R) is met with y_min of order m/Lam for every m.
C. Broken control: the constant 1 replaced by 1/3 must fail on some cycle (witness).
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import math

getcontext().prec = 60
LN2, LN3 = Decimal(2).ln(), Decimal(3).ln()
DELTA = float(LN3 / LN2)


def T(x: int, d: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + d) // 2


def find_cycles(d: int, starts: int, maxsteps: int = 20000, cap: int = 10**40) -> set[tuple[int, ...]]:
    found: set[tuple[int, ...]] = set()
    seen_global: set[int] = set()
    for x0 in range(1, starts + 1):
        x, path = x0, {}
        for i in range(maxsteps):
            if x in seen_global or x > cap:
                break
            if x in path:
                cyc = [x]
                y = T(x, d)
                while y != x:
                    cyc.append(y)
                    y = T(y, d)
                k = cyc.index(min(cyc))
                found.add(tuple(cyc[k:] + cyc[:k]))
                break
            path[x] = i
            x = T(x, d)
        seen_global.update(path)
    return found


def runs(cyc: tuple[int, ...]) -> list[tuple[int, int, int]]:
    """(run start a, odd-run length k, even-run length l), cycle starts at its minimum."""
    n = len(cyc)
    out = []
    i = 0
    while i < n:
        a, k = cyc[i], 0
        while cyc[(i + k) % n] % 2 == 1:
            k += 1
        l = 0
        while cyc[(i + k + l) % n] % 2 == 0:
            l += 1
        out.append((a, k, l))
        i += k + l
    return out


def part_a() -> None:
    tot = fail_I1 = fail_L20 = fail_I1d = fail_R = 0
    slack_min = 1e9
    wit_I1 = wit_L20 = None
    broken_wit = None
    for d in range(1, 400, 2):
        if d % 3 == 0:
            continue
        for cyc in find_cycles(d, 600 if d > 1 else 2000):
            if all(x % d == 0 for x in cyc):
                continue  # scaled copy of a smaller world
            S = len(cyc)
            K = sum(x % 2 for x in cyc)
            lam = S * LN2 - K * LN3
            rs = runs(cyc)
            rhs = sum(Decimal(d) / a for a, _, _ in rs)
            tot += 1
            if not lam < rhs:
                fail_R += 1
            slack_min = min(slack_min, float(rhs / lam))
            if broken_wit is None and not lam < rhs / 3:
                broken_wit = (d, cyc[0], S, K, len(rs), float(lam), float(rhs / 3))
            for j, (a, k, _) in enumerate(rs):
                y = Fraction(a, d)
                if y < 2**k - 1:
                    fail_I1 += 1
                    if wit_I1 is None and cyc[0] > d:
                        wit_I1 = (d, cyc[0], a, k)
                if a < 2**k - d:
                    fail_I1d += 1
                yn = Fraction(rs[(j + 1) % len(rs)][0], d)
                if y > 3 and not math.log(yn) < DELTA * math.log(y):
                    fail_L20 += 1
                    if wit_L20 is None:
                        wit_L20 = (d, cyc[0], a, rs[(j + 1) % len(rs)][0])
    print(f"A. world cycles (d<400, primitive in their world): {tot}")
    print(f"   (R) Lam < sum d/a_j failures: {fail_R}; least ratio rhs/Lam = {slack_min:.4f}")
    print(f"   (I1) y_j >= 2^k_j - 1 failures (run starts): {fail_I1}; witness (d, xmin, a, k) = {wit_I1}")
    print(f"   (I1d) a_j >= 2^k_j - d failures: {fail_I1d}")
    print(f"   (L20) y_(j+1) < y_j^delta failures (y_j>3): {fail_L20}; witness (d, xmin, a, a_next) = {wit_L20}")
    print(f"C. broken constant 1/3: witness (d, xmin, S, K, m, Lam, sum d/(3a)) = {broken_wit}")


def lap_min(word: list[int]) -> tuple[Fraction, Fraction]:
    """Rational periodic point of the ordinary shortcut map for a 0/1 word; return
    (min over rotations, lam-free check value)."""
    S = len(word)
    # direct composition with Fractions (clear and exact)
    vals = []
    for r in range(S):
        w = word[r:] + word[:r]
        a, b = Fraction(1), Fraction(0)  # x_i = a*x0 + b
        for bit in w:
            if bit:
                a, b = a * 3 / 2, (3 * b + 1) / 2
            else:
                a, b = a / 2, b / 2
        x0 = b / (1 - a)
        vals.append(x0)
    return min(vals), max(vals)


def balanced_word(S: int, K: int, m: int) -> list[int]:
    ks = [(K * (j + 1)) // m - (K * j) // m for j in range(m)]
    ls = [((S - K) * (j + 1)) // m - ((S - K) * j) // m for j in range(m)]
    w: list[int] = []
    for k, l in zip(ks, ls):
        w += [1] * k + [0] * l
    return w


def part_b() -> None:
    print("B. rational balanced m-run laps: y_min*Lam/m (and is word primitive with exactly m runs)")
    for S, K in [(65, 41), (130, 82), (149, 94), (485, 306)]:
        lam = S * LN2 - K * LN3
        row = []
        for m in sorted({1, 2, 3, 5, 8, 13, 21, S - K, max(1, (S - K) // 2)}):
            if m > min(K, S - K):
                continue
            w = balanced_word(S, K, m)
            ymin, ymax = lap_min(w)
            row.append(f"m={m}: {float(ymin) * float(lam) / m:.3f}")
        print(f"   S={S} K={K} Lam={float(lam):.3e}: " + ", ".join(row))


if __name__ == "__main__":
    part_a()
    part_b()
