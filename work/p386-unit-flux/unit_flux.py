"""Unit-class flux cancellation for T_d (think-50db878211b8). Stdlib only.

T_d(x) = x/2 (x even), (3x+d)/2 (x odd).  Units U_d = {x : gcd(x, d) = 1}.
Checks, all with bounds fixed in advance:
  C1  T_d maps units to units and non-units to non-units (x <= 10^6, d in DS).
  C2  basin labels g (cycle through 1 vs the rest) on x <= NMAX; zero-extended label g0
      is T_d-invariant on ALL x >= 1 (exhaustive).
  C3  flux R_h(X) = sum_{X/2<m<=X} h(m)/m - sum_{X<m<=3X/2} h(m)/m for h = g0 o P, g0 o Q,
      P(n) = n, Q(n) = 3n + 2d; difference -> 0, and R_{g0}(X) settles to a constant.
  C4  mod-3 equidistribution among units of g0 in the class 2d mod 3 (the one input used).
  C5  scale identity H(a,b) = H(a/2,b/2)/2 + O(a,b) (exact, rational) and
      O(a,b) = sum_{y = 2d mod 3, unit, (3a+d)/2 < y <= (3b+d)/2} g(y) * 3/(2y-d) (exact).
  C6  negative controls: wrong class (d mod 3) in C5; a non-invariant label.
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction


def step(x: int, d: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + d) // 2


def labels(d: int, nmax: int, cap: int = 100000) -> tuple[bytearray, dict[int, int]]:
    """lab[x] = cycle id (1 = cycle through 1 if 1 is periodic) for 1 <= x <= nmax."""
    lab = bytearray(nmax + 1)
    cyc_min: dict[int, int] = {}  # cycle min -> id
    nxt = 1
    for x in range(1, nmax + 1):
        y = x
        seen: set[int] = {x}
        while True:
            y = step(y, d)
            if y < x:
                lab[x] = lab[y]
                break
            if y in seen:
                # entered a cycle whose values are all >= x; identify it by its minimum
                c = [y]
                z = step(y, d)
                while z != y:
                    c.append(z)
                    z = step(z, d)
                mn = min(c)
                if mn not in cyc_min:
                    cyc_min[mn] = nxt
                    nxt += 1
                    if nxt > 250:
                        raise SystemExit("too many cycles")
                lab[x] = cyc_min[mn]
                break
            seen.add(y)
            if len(seen) > cap:
                raise SystemExit(f"orbit of {x} exceeds cap (d={d})")
    return lab, cyc_min


def main() -> None:
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 3_000_000
    ds = [1, 5, 23, 29, 1091]
    for d in ds:
        # C1
        bad = sum(
            1
            for x in range(1, 10**6 + 1)
            if (math.gcd(x, d) == 1) != (math.gcd(step(x, d), d) == 1)
        )
        print(f"d={d} C1 unit-preservation failures x<=1e6: {bad}")
        lab, cyc = labels(d, nmax)
        one = lab[1]
        unit = [math.gcd(x, d) == 1 for x in range(nmax + 1)]
        if d == 23:
            qr = {(i * i) % 23 for i in range(1, 23)}
            g0 = bytearray(1 if (x > 0 and unit[x] and x % 23 in qr) else 0 for x in range(nmax + 1))
            name = "QR mod 23"
        else:
            tgt = cyc[77213] if (d == 1091 and 77213 in cyc) else one
            g0 = bytearray(1 if (x > 0 and unit[x] and lab[x] == tgt) else 0 for x in range(nmax + 1))
            name = f"basin of cycle {77213 if tgt != one else 'of 1'} (of {len(cyc)} cycles: mins {sorted(cyc)[:8]})"
        # C2: invariance of zero-extension on all x with step(x) <= nmax
        lim = (2 * nmax - d) // 3
        defects = [x for x in range(1, lim + 1) if g0[step(x, d)] != g0[x]]
        print(f"d={d} label {name}; C2 defects of g0 on x<={lim}: {len(defects)} (first {defects[:5]})")
        dens = sum(g0[1:nmax + 1]) / max(1, sum(unit[1:nmax + 1]))
        print(f"d={d} share of label 1 among units <= {nmax}: {dens:.4f}")
        # prefix harmonic sums
        pre = [0.0] * (nmax + 1)
        acc = 0.0
        for m in range(1, nmax + 1):
            if g0[m]:
                acc += 1.0 / m
            pre[m] = acc

        def H(a: float, b: float) -> float:
            return pre[int(b)] - pre[int(a)]

        def R_id(X: float) -> float:
            return H(X / 2, X) - H(X, 1.5 * X)

        # R for g0 o Q: sum over n of g0(3n+2d)/n
        def R_Q(X: float) -> float:
            def S(a: float, b: float) -> float:
                return math.fsum(g0[3 * n + 2 * d] / n for n in range(int(a) + 1, int(b) + 1))
            return S(X / 2, X) - S(X, 1.5 * X)

        xs = [x for x in (10**3, 10**4, 10**5, 3 * 10**5, 10**6) if 4.5 * x + 2 * d + 2 <= nmax] + [int((nmax - 2 * d - 2) / 4.5)]
        for X in xs:
            r1, r2 = R_id(X), R_Q(X)
            print(f"d={d} C3 X={X}: R_g0={r1:+.6f} R_g0oQ={r2:+.6f} diff={r1 - r2:+.2e}")
        # C4: mod-3 equidistribution among units weighted 1/y in class 2d mod 3
        for X in [10**4, 10**5, nmax // 2]:
            tot = math.fsum(g0[y] / y for y in range(X // 2 + 1, X + 1))
            cls = math.fsum(g0[y] / y for y in range(X // 2 + 1, X + 1) if y % 3 == (2 * d) % 3)
            print(f"d={d} C4 window ({X//2},{X}]: 3*class(2d mod 3)/all = " + (f"{3 * cls / tot:.5f}" if tot else "n/a (label empty)"))
        # C5 exact identities on a window, and C6 negative control (wrong class)
        a, b = 20000, 40000
        if a > 2 * d + 10:
            Hab = sum(Fraction(1, m) for m in range(a + 1, b + 1) if g0[m])
            Ev = sum(Fraction(1, m) for m in range(a + 1, b + 1) if g0[m] and m % 2 == 0)
            Hh = sum(Fraction(1, y) for y in range(a // 2 + 1, b // 2 + 1) if g0[y])
            Od = sum(Fraction(1, m) for m in range(a + 1, b + 1) if g0[m] and m % 2 == 1)
            lo, hi = (3 * a + d) // 2, (3 * b + d) // 2
            Od2 = sum(
                Fraction(3, 2 * y - d)
                for y in range(lo + 1, hi + 1)
                if y % 3 == (2 * d) % 3 and g0[y] and (2 * y - d) % 3 == 0 and (2 * y - d) // 3 % 2 == 1
            )
            wrong = sum(
                Fraction(3, 2 * y - d) for y in range(lo + 1, hi + 1) if y % 3 == d % 3 and g0[y]
            )
            print(f"d={d} C5 even part = H(a/2,b/2)/2 exactly: {Ev == Hh / 2}; odd part via (2y-d)/3: {Od == Od2};"
                  f" H(a,b) - H/2 - O = {float(Hab - Hh / 2 - Od):.1e}")
            print(f"d={d} C6 wrong class (d mod 3) in the exact odd-part formula: equal={Od == wrong} (must be False);"
                  f" relative gap {float(abs(Od - wrong) / Od) if Od else float('nan'):.1e}")
    # C6b: non-invariant label (x mod 7 in {1,2,3}) for d=1: C2 must report many defects
    d = 1
    g = bytearray(1 if x % 7 in (1, 2, 3) else 0 for x in range(10**5 + 1))
    lim = (2 * 10**5 - 1) // 3
    print("C6b non-invariant label defects (d=1, x mod 7 in {1,2,3}):",
          sum(1 for x in range(1, lim + 1) if g[step(x, d)] != g[x]))


if __name__ == "__main__":
    main()
