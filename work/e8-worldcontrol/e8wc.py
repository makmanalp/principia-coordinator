#!/usr/bin/env python3 -I
"""World control for anton's E8 / two-pole tests (n-dc330674cd, n-052644d92d, n-9d640674a1, n-ab81473724).

Own stdlib reimplementation from the notes' stated method; none of the attached archive code was run.
Exact integers / Fractions everywhere a comparison is made; floats only for printing and where a line says so.

World (m, delta): odd map S(x) = (m*x + delta) / 2^a with all twos removed (m = 3 or 5).
Word (a_1..a_n):  (P, d) <- (m*P + d, 2^a * d) from (0, 1)   [the same in every world delta]
                  d*y = m^n * x + delta*P,   y = S^n(x)
Reading:          1 - R = m^n x / (d y) = prod_j  m x_j / (m x_j + delta),   R = delta P / (d y)

usage: e8wc.py check | msum NMAX | pole1 XMAX | periodic | pole2 B | planted B J
"""
import sys
from fractions import Fraction as Fr
from math import gcd, log


def v2(n):
    return (n & -n).bit_length() - 1


def step(x, m=3, delta=1):
    """one odd step; returns (next odd, gap)"""
    t = m * x + delta
    a = v2(t)
    return t >> a, a


def word_of(x, n, m=3, delta=1):
    gaps, orb = [], [x]
    for _ in range(n):
        x, a = step(x, m, delta)
        gaps.append(a)
        orb.append(x)
    return gaps, orb


def Pd(gaps, m=3):
    P, d = 0, 1
    for a in gaps:
        P, d = m * P + d, d << a
    return P, d


def least_end(P, d, n, m=3, delta=1, k=0, b=0):
    """least odd U in [1, 2 m^(n+k)) with U = (delta P + m^n b)/d mod m^(n+k); start x = (dU - delta P)/m^n"""
    Q = m ** n
    M = m ** (n + k)
    U = (delta * P + Q * b) * pow(d, -1, M) % M
    if U % 2 == 0:
        U += M
    x, rem = divmod(d * U - delta * P, Q)
    assert rem == 0
    return U, x


def sigma3_table(N):
    s = [0] * (N + 1)
    for i in range(1, N + 1):
        c = i ** 3
        for j in range(i, N + 1, i):
            s[j] += c
    return s


# ---------------------------------------------------------------- task 1: reproduce stated values
def cmd_check():
    ok = True

    def say(name, cond, extra=""):
        nonlocal ok
        ok &= bool(cond)
        print(("PASS " if cond else "FAIL ") + name + ("  " + extra if extra else ""))

    # 7 -> 11 -> 17 -> 13, last split 19 + 189 = 16 * 13  (n-9d640674a1)
    g, orb = word_of(7, 3)
    P, d = Pd(g)
    say("7->11->17->13 split", orb == [7, 11, 17, 13] and (P, 27 * 7, d) == (19, 189, 16) and P + 189 == d * 13,
        f"gaps={g} P={P} W=189 d={d}")
    # world 5 control: 19 -> 31 -> 49 -> 19, N(u)=5P=95, N(w)=513, sin^2 = 27/32
    g, orb = word_of(19, 3, 3, 5)
    P, d = Pd(g)
    say("3x+5 cycle 19", orb == [19, 31, 49, 19] and 5 * P == 95 and 27 * 19 == 513 and 95 + 513 == d * 19
        and Fr(513, d * 19) == Fr(27, 32), f"gaps={g} 5P={5*P} W=513 d={d} sin^2={Fr(513, d*19)}")
    # world -1: 5 -> 7 -> 5 contributes 9/8 per lap
    g, orb = word_of(5, 2, 3, -1)
    P, d = Pd(g)
    say("3x-1 cycle 5<->7", orb == [5, 7, 5] and Fr(9 * 5, d * 5) == Fr(9, 8) and d * 5 == 45 - P,
        f"gaps={g} P={P} d={d} W/(dy)={Fr(45, d*5)}")
    # 3 -> 5 -> 1 (plus), 3 -> 1 (minus)
    say("3->5->1 / 3->1", word_of(3, 2)[1] == [3, 5, 1] and word_of(3, 1, 3, -1)[1] == [3, 1])
    # ray 29 prefix (n-052644d92d): T^24(5004055690642 + 2972033482752 t) = b + 3^25 t, bits 010111000011111000101111
    b29 = 1426592066453
    good = True
    for t in (0, 1, 2, 5, 10 ** 6, 2 ** 70 + 3):
        x = 5004055690642 + 2972033482752 * t
        bits = ""
        for _ in range(24):
            bits += str(x & 1)
            x = (3 * x + 1) // 2 if x & 1 else x // 2
        good &= bits == "010111000011111000101111" and x == b29 + 3 ** 25 * t
    say("ray-29 prefix T^24", good and 2972033482752 == 2 ** 24 * 3 ** 11 and bits.count("1") == 14,
        "slope 2^24*3^11, 14 odd steps")
    # lift step: for odd z>1 prime to 3 there is 1<=a<=2*3^k with v=(2^a z-1)/3 = b mod 3^k, z/2<=v<=L z
    k = 2
    L = 2 ** (2 * 3 ** k)
    good, cnt = True, 0
    for z in range(5, 4000, 2):
        if z % 3 == 0:
            continue
        for b in (1, 2, 4, 5, 7, 8):
            a = next(a for a in range(1, 2 * 3 ** k + 1) if (pow(2, a, 3 ** (k + 1)) * z - 3 * b - 1) % 3 ** (k + 1) == 0)
            v = (2 ** a * z - 1) // 3
            good &= (2 ** a * z - 1) % 3 == 0 and v % 9 == b and v % 2 == 1 and step(v)[0] == z and 2 * v >= z and v <= L * z
            cnt += 1
    say("ternary-class lift (k=2)", good, f"{cnt} lifts")
    # finite list at k=0: x is the least positive odd start with those gaps, S^m x = U, R = P/(dU) = 1-prod(1-f)
    good, cnt = True, 0
    for x0 in range(1, 3000, 2):
        for n in (1, 2, 5, 9):
            g, orb = word_of(x0, n)
            P, d = Pd(g)
            U, x = least_end(P, d, n)
            pr = Fr(1)
            for z in orb[:-1]:
                pr *= Fr(3 * z, 3 * z + 1)
            good &= (x0 - x) % (2 * d) == 0 and 0 < x <= x0 and word_of(x, n)[0] == g and word_of(x, n)[1][-1] == U
            good &= 1 - Fr(P, d * orb[-1]) == pr
            cnt += 1
    say("finite list / reading identity (world 1)", good, f"{cnt} (start, depth) pairs")
    # same identity in worlds 5, -1, 7 and multiplier 5
    good, cnt = True, 0
    for (m, dl) in ((3, 5), (3, -1), (3, 7), (5, 1)):
        for x0 in range(1, 1500, 2):
            if gcd(x0, abs(dl)) != 1:
                continue
            for n in (1, 3, 8):
                g, orb = word_of(x0, n, m, dl)
                P, d = Pd(g, m)
                pr = Fr(1)
                for z in orb[:-1]:
                    pr *= Fr(m * z, m * z + dl)
                good &= d * orb[-1] == m ** n * x0 + dl * P and Fr(m ** n * x0, d * orb[-1]) == pr
                U, x = least_end(P, d, n, m, dl)
                good &= (x0 - x) % (2 * d) == 0 and (orb[-1] - U) % (2 * m ** n) == 0
                cnt += 1
    say("d*y = m^n x + delta*P and reading identity (worlds 3x+5, 3x-1, 3x+7, 5x+1)", good, f"{cnt} pairs")
    print("ALL PASS" if ok else "SOME FAIL")


# ---------------------------------------------------------------- shifted / unshifted sums over words
def words(n, m=3):
    """all positive gap words of length n with A <= 2n, as (P, d, A); count = C(2n, n)"""
    out = []

    def rec(j, P, d, A):
        if j == n:
            out.append((P, d, A))
            return
        P2 = m * P + d
        for a in range(1, 2 * n - A - (n - j - 1) + 1):
            rec(j + 1, P2, d << a, A + a)

    rec(0, 0, 1, 0)
    return out


SC = 10 ** 30


def cmd_msum(nmax):
    """M_n (n-ab81473724) by word enumeration, with exact floor/ceil rounding at 1e-30 per term.
    plus world delta>0:  Q^2 d^3 sigma3(U) / (dU - delta P)^5     (U = delta r mod Q, U odd in [1,2Q), U != 1)
    minus world:         Q^2 sigma3(U) (dU + P) / (d^3 U^6)       (U = -r mod Q)
    unshifted:           Q^2 sigma3(U) / (d^2 U^5)
    For delta = 5 the sum is also split by 5 | U (the copy of world 1) / 5 !| U (new starts)."""
    sig = sigma3_table(2 * 3 ** nmax)
    print("# n words | world | shifted M_n in [lo, hi] | unshifted | max F=1/(1-R) (argmax start x -> U, A)")
    for n in range(1, nmax + 1):
        W = words(n)
        Q = 3 ** n
        for dl in (1, -1, 5):
            lo = hi = ulo = 0
            lo5 = ulo5 = 0  # delta=5: part with 5 !| U
            best = (Fr(0), None)
            for (P, d, A) in W:
                U = dl * P * pow(d, -1, Q) % Q
                if U % 2 == 0:
                    U += Q
                if U == 1 or (dl == 5 and U == 5):
                    continue
                num = d * U - dl * P
                if num <= 0:
                    continue
                x = num // Q
                if dl > 0:
                    t = Q * Q * d ** 3 * sig[U] * SC // num ** 5
                else:
                    t = Q * Q * sig[U] * num * SC // (d ** 3 * U ** 6)
                if dl > 0:
                    u = Q * Q * sig[U] * SC // (d * d * U ** 5)
                else:   # mirrored escape detector: sigma3/(y^3 x^2) * (y/(y+r))^2
                    u = Q * Q * sig[U] * d * d * SC // (U * num ** 4)
                lo += t
                hi += t + 1
                ulo += u
                if dl == 5 and U % 5:
                    lo5 += t
                    ulo5 += u
                F = Fr(d * U, num) if dl > 0 else Fr(num, d * U)
                if F > best[0]:
                    best = (F, (x, U, A))
            extra = ""
            if dl == 5:
                extra = f" | 5!|U part: shifted {lo5/SC:.12f} unshifted {ulo5/SC:.3e}"
            print(f"{n:2d} {len(W):8d} | {dl:+d} | [{lo/SC:.12f}, {hi/SC:.12f}] | {ulo/SC:.6e} | "
                  f"{float(best[0]):.6f} {best[1]}{extra}", flush=True)


# ---------------------------------------------------------------- pole 1
def cycles(m, dl, xmax, cap=10 ** 5):
    """cycles of the odd map met from odd starts <= xmax (gcd(x, delta) = 1). cap on steps / on size 2^400."""
    found = {}
    fate = {}
    for x0 in range(1, xmax + 1, 2):
        if gcd(x0, abs(dl)) != 1:
            continue
        seen = {}
        x = x0
        i = 0
        while x not in seen and i < cap and x.bit_length() < 400:
            seen[x] = i
            x = step(x, m, dl)[0]
            i += 1
        if x in seen:
            cyc = [x]
            y = step(x, m, dl)[0]
            while y != x:
                cyc.append(y)
                y = step(y, m, dl)[0]
            mn = min(cyc)
            found.setdefault(mn, len(cyc))
            fate[mn] = fate.get(mn, 0) + 1
        else:
            fate["ESC"] = fate.get("ESC", 0) + 1
    return found, fate


def trip_depth(x, dl, nmax=10 ** 6):
    """least N with reading past the threshold N+1:  prod_{j<N} (3x_j+delta)/(3x_j) >= N+1  (delta>0)
       or prod 3x_j/(3x_j+delta) >= N+1 (delta<0).   exact integers."""
    num = den = 1
    for N in range(1, nmax):
        a, b = (3 * x + dl, 3 * x) if dl > 0 else (3 * x, 3 * x + dl)
        num *= a
        den *= b
        x = step(x, 3, dl)[0]
        if num >= (N + 1) * den:
            return N
    return None


def cmd_pole1(xmax):
    print("== cycles and where the north threshold 1/(N+1) trips ==")
    for (m, dl, lim) in ((3, 1, 20001), (3, 5, 20001), (3, -1, 20001), (3, 7, 5001), (3, 11, 5001), (3, 13, 5001)):
        found, fate = cycles(m, dl, lim)
        print(f"world {m}x{dl:+d}: odd starts <= {lim} prime to {abs(dl)}: fates {fate}")
        for mn, n in sorted(found.items()):
            g, orb = word_of(mn, n, m, dl)
            P, d = Pd(g, m)
            A = sum(g)
            assert orb[-1] == mn and mn * (d - m ** n) == dl * P
            trivial = (dl > 0 and mn == 1) or (dl == -1 and mn == 1)
            N = trip_depth(mn, dl)
            print(f"   cycle min={mn} n={n} A={A} P={P}  x*(2^A-3^n)=delta*P: {mn}*({d - m**n}) = {dl}*{P}"
                  f"  per-lap factor 2^A/3^n={d / m**n:.6f}  north threshold N+1 first passed at depth N={N}"
                  f" ({N / n:.1f} laps){'  [designated cycle]' if trivial else ''}")
    # sup of the correction product on orbits that have no repeated state
    print("== sup over starts of F = prod over distinct states (designated cycle excluded) ==")
    # world 1: F(x) = prod_{z on orbit, z>1} (1 + 1/(3z)); memo below x (floats, then exact for the argmax)
    F = [1.0] * (xmax + 2)
    steps = [0] * (xmax + 2)
    best = (0.0, 0)
    recs = []
    for x0 in range(3, xmax + 1, 2):
        f = 1.0
        x = x0
        s = 0
        while x >= x0:
            f *= 1.0 + 1.0 / (3 * x)
            x = step(x)[0]
            s += 1
        f *= F[x]
        F[x0] = f
        steps[x0] = s + steps[x]
        if f > best[0]:
            best = (f, x0)
            recs.append((x0, f, steps[x0]))
    x0 = best[1]
    ex = Fr(1)
    x = x0
    while x > 1:
        ex *= Fr(3 * x + 1, 3 * x)
        x = step(x)[0]
    print(f"world 3x+1: all odd x <= {xmax} reach 1; sup F = {best[0]:.9f} at x = {x0} "
          f"({steps[x0]} odd steps; exact {float(ex):.12f}); threshold there would be N+1 = {steps[x0] + 1}")
    print("   record starts (x, F, odd steps):", [(a, round(b, 6), c) for a, b, c in recs[-8:]])
    worst = max(range(3, xmax + 1, 2), key=lambda z: steps[z])
    print(f"   longest: x={worst} with {steps[worst]} odd steps, F={F[worst]:.6f}; "
          f"max over x of F/(N+1) is at tiny x: 3 -> {F[3] / (steps[3] + 1):.4f}")
    for (dl, lim) in ((5, min(xmax, 10 ** 6)), (-1, min(xmax, 10 ** 6)), (7, min(xmax, 10 ** 5))):
        best = (Fr(0), 0, 0)
        bestf = (0.0, 0, 0)
        desig = {1} if dl != 5 else {1}
        for x0 in range(3, lim + 1, 2):
            if gcd(x0, abs(dl)) != 1:
                continue
            seen = set()
            x = x0
            f = 1.0
            while x not in seen and x not in desig:
                seen.add(x)
                f *= (1.0 + dl / (3.0 * x)) if dl > 0 else 3.0 * x / (3.0 * x + dl)
                x = step(x, 3, dl)[0]
            if f > bestf[0]:
                bestf = (f, x0, len(seen))
        print(f"world 3x{dl:+d}: odd x <= {lim} prime to {abs(dl)}: sup of the product over the distinct states "
              f"(transient + one lap) = {bestf[0]:.6f} at x = {bestf[1]} ({bestf[2]} states; N+1 = {bestf[2] + 1})")


def cmd_periodic():
    """periodic words read in world 1: real and 3-adic limits of P/d coincide (= x* = P_C/(2^A-3^n)).
    If x* is not an integer the world-1 reading is < p / 3^(nL)."""
    print("== cycle words of other worlds, read in world 1 (least start with gaps C^L) ==")
    for (dl, mn, n) in ((5, 19, 3), (5, 23, 3), (5, 187, 17), (5, 347, 17), (7, 5, 2), (-1, 5, 2), (-1, 17, 7)):
        g, orb = word_of(mn, n, 3, dl)
        PC, dC = Pd(g)
        QC = 3 ** n
        xs = Fr(PC, dC - QC)
        ok = True
        rows = []
        for L in range(1, 9):
            P, d = Pd(g * L)
            Q = QC ** L
            assert P * (dC - QC) == PC * (d - Q)            # r_L = x*(1 - (Q_C/d_C)^L)
            assert (P * xs.denominator - xs.numerator * d) % Q == 0   # r_L = x* in Z/3^(nL)
            U, x = least_end(P, d, n * L)
            R = Fr(P, d * U)
            ok &= xs.denominator * U % Q == xs.numerator % Q
            if xs > 0 and xs.denominator > 1:
                ok &= R * Q < xs.numerator
            # world dl itself: reading at the cycle
            Ud, xd = least_end(P, d, n * L, 3, dl)
            rows.append((L, x.bit_length(), float(R), log(float(R)) / (n * L)))
            if Q > 2 * mn:
                ok &= (Ud == mn and xd == mn)
        print(f"word of the {mn}-cycle of 3x{dl:+d}: gaps {g if n < 8 else str(g[:6]) + '...'} x* = {xs} "
              f"(world-1 cycle iff integer); checks {'PASS' if ok else 'FAIL'}")
        print("    L, bits of least world-1 start, world-1 R_L, log(R_L)/depth:",
              [(a, b, f"{c:.3e}", round(e, 3)) for a, b, c, e in rows[:6]])
    # all words to depth 11: is (2^A - 3^n) | P ever true off the words 2^n ?
    print("== cycle equation over all words with A <= 2n: (2^A - 3^n) | delta*P ==")
    for n in range(1, 12):
        W = words(n)
        Q = 3 ** n
        hit = {1: 0, 5: 0, -1: 0, 7: 0}
        for (P, d, A) in W:
            D = d - Q
            for dl in hit:
                if (dl * P) % D == 0 and dl * P // D > 0:
                    xst = dl * P // D
                    if gcd(xst, abs(dl)) == 1 and not (xst == 1 and dl in (1, -1)):
                        hit[dl] += 1
        print(f"   n={n:2d} words={len(W):7d}: words with a new integer cycle point (rotations counted, "
              f"multiples of |delta| and the cycle 1 of worlds +1/-1 dropped): {hit}")


# ---------------------------------------------------------------- pole 2 (proxy scales)
def band_run(m, dl, B, n, desig, planted=None, coprime=True):
    """starts x <= B odd; depth n; reading R_n; weight (1-R)/x = m^n/(d y).
    returns dict h -> (count, weight) for the band 1/(64H) <= R <= 1/H, H=2^h, plus the cap R < 1/(64H)."""
    band = {}
    cap = {}
    Q = m ** n
    for x0 in range(1, B + 1, 2):
        if coprime and abs(dl) > 1 and x0 % abs(dl) == 0:
            continue
        if planted is not None and x0 in planted:
            num = den = 1                      # planted steps x -> 3x pay no correction: R = 0 exactly
        else:
            x = x0
            A = 0
            for _ in range(n):
                t = m * x + dl
                a = (t & -t).bit_length() - 1
                x = t >> a
                A += a
            if x in desig:
                continue
            num, den = Q * x0, x << A          # 1 - R = num/den  (delta>0);  W/(dy) = num/den > 1 (delta<0)
        Rn = den - num if dl > 0 else num - den   # R = Rn/den >= 0 (minus world: W/(dy) - 1 plays the role of R)
        assert Rn >= 0
        w = (num / den) / x0 if dl > 0 else 1.0 / x0
        for h in range(1, 15):
            H = 1 << h
            if Rn * H <= den:
                if Rn * 64 * H >= den:
                    c, s_ = band.get(h, (0, 0.0))
                    band[h] = (c + 1, s_ + w)
                else:
                    c, s_ = cap.get(h, (0, 0.0))
                    cap[h] = (c + 1, s_ + w)
    return band, cap


def show(tag, band, cap, L=4):
    print(f"  {tag}")
    print("     H      band count  band weight   threshold 1/(128*L*H)  ratio | below-band (R<1/(64H)) count weight")
    for h in range(1, 15):
        H = 1 << h
        c, s = band.get(h, (0, 0.0))
        c2, s2 = cap.get(h, (0, 0.0))
        th = 1 / (128 * L * H)
        print(f"   {H:6d}  {c:8d}  {s:.6e}  {th:.3e}  {s / th:9.3f} | {c2:7d} {s2:.6e}")


def cmd_pole2(B):
    from math import ceil
    n0 = ceil(log(B) / log(1.2))
    print(f"== south band at proxy scale: odd starts x <= B = {B}; admissible depth n >= {n0} ((6/5)^n >= B) ==")
    print("   (the theorem's own scale is B = 4*(2^17 H)^29; these runs only show how the band behaves per world)")
    for (m, dl, desig, Bm, depths) in (
            (3, 1, {1}, B, (n0, 2 * n0, 4 * n0)),
            (3, 5, {1}, B, (n0, 2 * n0, 4 * n0)),
            (3, -1, {1}, B, (n0, 2 * n0, 4 * n0)),
            (5, 1, {1, 3}, min(B, 100000), (n0, 2 * n0))):
        for n in depths:
            band, cap = band_run(m, dl, Bm, n, desig)
            show(f"world {m}x{dl:+d}, B={Bm}, depth n={n}", band, cap)
            sys.stdout.flush()


def cmd_planted(B, J):
    from math import ceil
    n0 = ceil(log(B) / log(1.2))
    n = 4 * n0
    pw = {3 ** j for j in range(J, 400)}
    print(f"== planted map T'': odd step x -> 3x on x = 3^j (j >= {J}), 3x+1 elsewhere; B={B}, depth n={n} ==")
    b1, c1 = band_run(3, 1, B, n, {1})
    b2, c2 = band_run(3, 1, B, n, {1}, planted=pw)
    show("3x+1 itself", b1, c1)
    show("planted T''  (escaping starts 3^j sit at R = 0 exactly)", b2, c2)
    s = sum(1 / 3 ** j for j in range(J, 400) if 3 ** j <= B)
    print(f"   sum of 1/x over the escaping odd starts 3^j <= B: {s:.6e}; south threshold at H=3^J: {1/(512*3**J):.3e}")


if __name__ == "__main__":
    c = sys.argv[1]
    if c == "check":
        cmd_check()
    elif c == "msum":
        cmd_msum(int(sys.argv[2]))
    elif c == "pole1":
        cmd_pole1(int(sys.argv[2]))
    elif c == "periodic":
        cmd_periodic()
    elif c == "pole2":
        cmd_pole2(int(sys.argv[2]))
    elif c == "planted":
        cmd_planted(int(sys.argv[2]), int(sys.argv[3]))
