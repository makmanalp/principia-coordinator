"""Independent finite checks for n-56b1ac5f3c (Signed copies up to peak ratio 6.15). Stdlib only.

Written from the note's statements (no code from the note). Pandoro408, 24 Dec 2026.
Run: python3 -I n2_checks.py
"""

import itertools
import random
from decimal import Decimal, getcontext
from fractions import Fraction
from math import floor

getcontext().prec = 60
LN2 = Decimal(2).ln()
A = Decimal(3).ln() / LN2  # log2 3


def lg(x: Decimal) -> Decimal:
    return x.ln() / LN2


def h2(t: Decimal) -> Decimal:
    return -(t * lg(t) + (1 - t) * lg(1 - t))


def U(q: int, t: Decimal) -> Decimal:
    return h2(t) + t * lg(Decimal(q - 1))


def V(q: int, t: Decimal) -> Decimal:
    s = ((Decimal(q - 1) * (1 - t)).sqrt() - t.sqrt()) ** 2
    return lg(Decimal(q)) / 2 * (1 + s / q)


def constants() -> None:
    print("== section 2/3 constants (Decimal, 60 digits; integer comparisons where stated) ==")
    print("log2(41/40) =", +lg(Decimal(41) / 40), "; (41/40)^10000 < 2^357 :", 41**10000 < 2**357 * 40**10000)
    P_over_m = Decimal("4.1")
    lam = Decimal("3.1") / 6  # K/(3m) with m >= 2(K-1)/3.1, K large
    print("Lambda bound K/(3m) -> 3.1/6 =", +lam, "< 0.52;  (P/m) e^Lambda =", +(P_over_m * lam.exp()), "< 8")
    r0 = 2 - A + (2 * A - 3) / A
    l343 = lg(Decimal(4) / 3) / A
    d = Decimal("0.0357")
    ex = r0 + d * l343
    print("r0 =", +r0, "< .5223:", r0 < Decimal(".5223"), "; log3(4/3) =", +l343, "< .262:", l343 < Decimal(".262"))
    print("1/(r0 + delta log3(4/3)) =", +(1 / ex), "> 1.88:", 1 / ex > Decimal("1.88"))
    print("  with the note's rounded r0=.5223, .262:", +(1 / (Decimal(".5223") + d * Decimal(".262"))))
    t3 = Decimal(".2669")
    u3, v3 = U(3, t3), V(3, t3)
    print("U3(.2669) =", +u3, " V3(.2669) =", +v3, " both > .919:", min(u3, v3) > Decimal(".919"))
    print("2^-.919 =", +(Decimal(2) ** Decimal("-0.919")), "< .529;  log2(1.529) =", +lg(Decimal("1.529")))
    print("1529^1000 < 2^613 * 1000^1000 :", 1529**1000 < 2**613 * 1000**1000)
    # inherited backward normalized costs (n-409463d55f) at theta2=.0333, theta3=.2669
    t2 = Decimal(".0333")
    for name, f in (("U", U), ("V", V)):
        c = ((2 * A - 3) * f(2, t2) + (2 - A) * f(3, t3)) / A
        print(f"inherited normalized backward cost {name} =", +c, "< .31165:", c < Decimal(".31165"))

    def expo(z: Decimal) -> Decimal:
        return (Decimal(".0165") + 2 * d + z * (Decimal(".31165") - Decimal(".387") * d / Decimal("1.585"))
                + max(Decimal(0), 1 - Decimal(".35") * z))

    for z in (Decimal("1.88"), 1 / Decimal(".35"), Decimal("3.001")):
        print(f"exponent at z={+z:.4f}: {+expo(z)}")
    # exact rational max over the piecewise-linear function on [1.88, 3.001]
    print("margin at z=1.88:", +(1 - expo(Decimal("1.88"))))
    print(".65*1.88 =", Decimal(".65") * Decimal("1.88"), "; 2*log2(3) =", +(2 * A), "> 3.001 (3^H > 4P)")
    print("H sigma vs d + 2: 2*log2 3 =", +(2 * A), "> 3.1")


def b_seq(K: int, S: int, t: int, n: int) -> list[int]:
    return [((t + i + 1) * S) // K - ((t + i) * S) // K for i in range(n)]


def phase(K: int, S: int, j: int) -> Fraction:
    return Fraction((j * S) % K, K)


def top_checks() -> None:
    print("\n== potential tops: clock pattern, separation, exact DP ratio ==")
    delta = Fraction(357, 10000)
    for K, S in ((53, 84), (306, 485), (665, 1054), (15601, 24727), (31867, 50508)):
        tops = [j for j in range(K) if phase(K, S, j) < delta]
        pat_ok = all(b_seq(K, S, j - 2, 4) == [2, 2, 1, 2] for j in tops)
        seps = sorted(((b - a) % K) for a, b in zip(tops, tops[1:] + tops[:1]))
        print(f"(K,S)=({K},{S}): {len(tops)} potential tops (density {len(tops)/K:.4f}), pattern 2,2,1,2 at all: "
              f"{pat_ok}, min separation {seps[0] if seps else None}")
    # exact DP: count height words h in {0,1,2}^n, h=2 exactly on a specified subset T of interior potential tops,
    # constraint h_{i+1} <= h_i + b_i - 1; compare with T empty.
    rng = random.Random(408)
    tested = mism = 0
    for K, S in ((53, 84), (306, 485), (665, 1054)):
        for t in range(K):
            for n in (3, 8, 15, 24, 36):
                b = b_seq(K, S, t, n)
                pot = [i for i in range(1, n - 1) if phase(K, S, t + i) < delta]
                subsets = [()] + [tuple(s) for k in range(1, len(pot) + 1) for s in itertools.combinations(pot, k)]
                if len(subsets) > 16:
                    subsets = subsets[:1] + rng.sample(subsets[1:], 15)
                base = None
                for T in subsets:
                    Ts = set(T)
                    cnt = {h: 1 for h in ((2,) if 0 in Ts else (0, 1))}
                    for i in range(n - 1):
                        allowed = (2,) if i + 1 in Ts else (0, 1)
                        new: dict[int, int] = {}
                        for h, c in cnt.items():
                            for h1 in allowed:
                                if h1 <= h + b[i] - 1:
                                    new[h1] = new.get(h1, 0) + c
                        cnt = new
                    tot = sum(cnt.values())
                    if T == ():
                        base = tot
                    else:
                        tested += 1
                        assert base is not None
                        if Fraction(tot, base) != Fraction(1, 3 ** len(T)):
                            mism += 1
    print(f"DP: {tested} (phase, length, nonempty top subset) cases, ratio == 3^-|T| failed in {mism}")


def centers() -> None:
    """Section 5: between two active-step starts the accumulated correction is nonzero (distinct inverse centers).
    Exhaustive over words of length <= 7: steps are inactive (0,0) or active (+-1,0)/(0,+-1); clocks in {1,2}.
    Broken input: also mark an inactive date."""
    print("\n== section 5/6: accumulated corrections between marked dates ==")
    steps = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)]
    zero_active = zero_broken = maxratio_viol = cases = 0
    witness = None
    for L in range(1, 8):
        for word in itertools.product(range(5), repeat=L):
            for clocks in itertools.product((1, 2), repeat=L):
                cases += 1
                # accumulated correction from date 0 to date L
                cp = cq = 0
                pw = 1
                for k in range(L):
                    ph, ps = steps[word[k]]
                    cp = 3 * cp + pw * ph
                    cq = 3 * cq + pw * ps
                    pw *= 2 ** clocks[k]
                zero = cp == 0 and cq == 0
                if word[0] != 0 and zero:
                    zero_active += 1
                if word[0] == 0 and zero and witness is None:
                    witness = (word, clocks)
                if word[0] == 0 and zero:
                    zero_broken += 1
                if abs(cp + cq) >= 8**L or abs(cp - cq) >= 8**L:
                    maxratio_viol += 1
                if word[0] != 0 and (cp + cq == 0 or cp - cq == 0):
                    zero_active += 1
    print(f"{cases} (word, clocks) cases; zero accumulated correction (vector or q+-p) when date 0 active: {zero_active}")
    print(f"broken (date 0 inactive, e.g. all-inactive stretch): {zero_broken} zero corrections, witness {witness}")
    print(f"|q+-p correction| >= 8^L: {maxratio_viol}")


def behrend() -> None:
    """Section 4: digit colouring with small parameters (t=1, l=2, u=64, B=u^l), check the digit-level property
    and the integer inequality (4) exhaustively on [0, N), N = min(32B, 2^20)."""
    print("\n== section 4: digit colouring, small instance ==")
    for t, l, u in ((1, 2, 64), (1, 3, 64), (2, 2, 128)):
        B = u**l
        dmax = u // (16 * t)
        vecs = list(itertools.product(range(dmax), repeat=l))
        freq: dict[int, int] = {}
        for v in vecs:
            s = sum(x * x for x in v)
            freq[s] = freq.get(s, 0) + 1
        s0 = max(freq, key=lambda s: freq[s])
        Aset = sorted(sum(x * u**k for k, x in enumerate(v)) for v in vecs if sum(x * x for x in v) == s0)
        diam = Aset[-1] - Aset[0]
        bad = 0
        for a in range(1, t + 1):
            for b in range(1, t + 1):
                Sset = set(Aset)
                for X in Aset:
                    for Z in Aset:
                        if (a * X + b * Z) % (a + b) == 0:
                            Y = (a * X + b * Z) // (a + b)
                            if Y in Sset and not (X == Y == Z):
                                bad += 1
        # cover of [0,B) by translates: each colour = uncovered part of the translate starting at the first
        # uncovered digit (a subset of a translate keeps both properties)
        col = [-1] * B
        ncol = 0
        for x0 in range(B):
            if col[x0] < 0:
                for x in Aset:
                    y = x - Aset[0] + x0
                    if y < B and col[y] < 0:
                        col[y] = ncol
                ncol += 1
        N = min(32 * B, 1 << 20)
        classes: dict[tuple[int, int], list[int]] = {}
        for x in range(N):
            classes.setdefault((col[x % B], col[x // B]), []).append(x)
        viol = trip = 0
        worst = Fraction(10**9)
        for mem in classes.values():
            for x, y, z in itertools.combinations(mem, 3):
                for a in range(1, t + 1):
                    for b in range(1, t + 1):
                        trip += 1
                        lhs = abs(a * (y - x) - b * (z - y))
                        r = Fraction(lhs * 2 * B, z - x)
                        worst = min(worst, r)
                        if r < 1:
                            viol += 1
        print(f"t={t} l={l} u={u} B={B}: |A|={len(Aset)}, diam {diam} <= B/(8t)={B//(8*t)}: {diam <= B/(8*t)}, "
              f"digit solutions {bad}, colours {ncol}; (4) on [0,N): {trip} triple-(a,b) tests, "
              f"violations {viol}, min |..|*2B/(z-x) = {float(worst):.3f}")


if __name__ == "__main__":
    constants()
    top_checks()
    centers()
    behrend()
