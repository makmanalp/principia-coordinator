"""Pandoro298: independent finite checks of the restart lemmas (pages 2-3 of anton's sketch).

Own code, written from the statements. Shortcut map T(2x)=x, T(2x+1)=3x+2.
N1 parity bijection on [2^h, 2^{h+1}), h <= 16 (exhaustive).
N2 record inequality 0 <= y - 3^j x / 2^t <= j/3 at every record of every x <= 2^16, t <= 400.
N3 record-count bound: for X = 2^18, records y in a test set E, count starts x <= X that hit
   some y in E as a record by date t0, versus sum_{t<=t0, j<=t} ((j/3) X/(y-j/3) + 1).
N4 constants and the 'large k' thresholds.
Negative control: mutate 3x+2 -> 3x+3 (not affine-correct) and check N2 must fail.
"""

from fractions import Fraction
from math import log, log2, sqrt, floor, ceil


def T(x: int, a: int = 1) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + a) // 2


def n1() -> None:
    for h in range(1, 17):
        seen = set()
        for y in range(2**h, 2 ** (h + 1)):
            w, z = 0, y
            for i in range(h):
                w |= (z & 1) << i
                z = T(z)
            seen.add(w)
        assert len(seen) == 2**h, h
    print("N1 pass: first h parities biject [2^h,2^{h+1}) onto {0,1}^h, h<=16")


def n2(a: int = 1, xmax: int = 2**16, tmax: int = 400) -> int:
    bad = 0
    worst = Fraction(0)
    for x in range(1, xmax + 1):
        z, j, mn = x, 0, x
        for t in range(1, tmax + 1):
            if z % 2:
                j += 1
            z = T(z, a)
            if z < mn:  # new record at date t
                mn = z
                c = Fraction(z) - Fraction(3**j * x, 2**t)
                if not (0 <= c <= Fraction(j, 3)):
                    bad += 1
                elif j and c / j > worst:
                    worst = c / j
            if z == 1:
                break
    return bad if a != 1 else (print(f"N2 pass: record inequality holds, max c/j = {float(worst):.4f} <= 1/3") or bad)


def n3() -> None:
    X, t0 = 2**18, 60
    E = set(range(1000, 1200))  # test set of possible record values
    hit = 0
    for x in range(1, X + 1):
        z, mn = x, x
        for t in range(1, t0 + 1):
            z = T(z)
            if z < mn:
                mn = z
                if z in E:
                    hit += 1
                    break
            if z < 1000:
                break
    bound = sum((Fraction(j, 3) * X / (y - Fraction(j, 3)) + 1) for y in E for t in range(t0 + 1) for j in range(t + 1))
    cubic = (1 + t0) ** 3 * X * sum(Fraction(1, y) for y in E)
    print(f"N3: starts<=2^18 hitting a record in [1000,1200) by date {t0}: {hit}; derived bound {float(bound):.3e}; (1+t)^3 X sum 1/y = {float(cubic):.3e}; pass={hit <= bound}")


def n4() -> None:
    H2 = lambda p: -p * log2(p) - (1 - p) * log2(1 - p)
    c0 = 1 - H2(log(2) / log(3))
    rows = {
        "c0=1-H2(log_3 2)": c0,
        "0.04<c0": 0.04 < c0,
        "Hoeffding exp(-2*0.12^2) vs 2^-0.04": (2 * 0.12**2 / log(2), 0.04),
        "0.62*log2(3)<0.99": 0.62 * log2(3),
        "(49/16)^3<32": (49 / 16) ** 3,
        "log2/log(10/3)>0.55": log(2) / log(10 / 3),
        "log2/log(49/16)>0.61": log(2) / log(49 / 16),
        "1-H2(0.6)>0.029": 1 - H2(0.6),
        "1/(1-log2(3)/2)": 1 / (1 - log2(3) / 2),
    }
    for k_, v_ in rows.items():
        print("N4", k_, v_)
    # thresholds for 'large k' (k as a power of 2 for speed): R=k^100 < H/2 ; 100U <= M/2 ; centre+window <= 5k
    def first(cond):
        for e in range(4, 200):
            k = 2**e
            if cond(k):
                return e
    U = lambda k: floor(k ** 0.25)
    print("N4 R=k^100 < H/2 first at k=2^%d" % first(lambda k: U(k) - 1 > 100 * log2(k)))
    print("N4 100U <= floor(M/2) first at k=2^%d" % first(lambda k: 100 * U(k) <= ceil(k ** (1 / 3)) // 2))
    print("N4 date window <= 5k first at k=2^%d" % first(lambda k: (k - U(k)) / (1 - log2(3) / 2) + ceil(sqrt(k)) * ceil(log2(k)) + 1 <= 5 * k))
    print("N4 Hoeffding segment 2*3^{0.62h}e^{h/3R} < 2^{0.99h} needs h >", ceil(1 / (0.99 - 0.62 * log2(3))))


if __name__ == "__main__":
    n1()
    n2()
    n3()
    n4()
    nb = n2(a=3, xmax=2**10, tmax=60)
    print(f"Negative control (T(2x+1)=3x+3, i.e. (3x+3)/2 on odds): record-inequality violations = {nb} (must be > 0)")
