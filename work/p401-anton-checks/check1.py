"""Finite checks for n-b873b14cc2 (anton, shifted Fourier profile), items (3)-(8).

Stdlib only. Written from the note's statements, not from any code of the author.
Run: python3 -I check1.py [--g]   (--g adds the slower G_{3c} vs G_c table)
"""

from __future__ import annotations

import cmath
import math
import sys
from itertools import combinations


def T(x: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def word(x: int, t: int) -> tuple[list[int], int]:
    """Positions of odd steps among the first t, and T^t x."""
    pos = []
    for j in range(t):
        if x % 2:
            pos.append(j)
        x = T(x)
    return pos, x


def check_antisymmetry(tmax: int = 14) -> None:
    """(a) F_t(y + 2^t) = -F_t(y), hence A_t(c) = 0 for every even c."""
    bad = 0
    for t in range(1, tmax + 1):
        for y in range(2**t):
            if (word(y, t)[1] - word(y + 2**t, t)[1]) % 2 == 0:
                bad += 1
    print(f"(a) F_t(y+2^t)=-F_t(y), t<={tmax}, all y<2^t: failures={bad}")


def check_bijection(tmax: int = 13) -> None:
    """(b) gap prefixes (E_1<...<E_d=t) <-> odd x mod 2^t with J_t(x)=d, y = T^t x."""
    fails = 0
    cells = 0
    for t in range(1, tmax + 1):
        for d in range(1, t + 1):
            seen = set()
            for pre in combinations(range(1, t), d - 1):
                E = list(pre) + [t]
                V2t = sum(3**j * 2 ** (t - E[j]) for j in range(d))  # 2^t V
                x0 = (-V2t * pow(3, -d, 2**t)) % 2**t  # unique residue of 3^d x + 2^t V = 0 mod 2^t
                pos, y = word(x0, t)
                ok = x0 % 2 == 1
                ok &= sorted(pos) == sorted(t - e for e in E)
                ok &= 3**d * x0 + V2t == 2**t * y
                ok &= (2**t * y - V2t) % 3**d == 0 and (2**t * y - V2t) // 3**d == x0
                ok &= word(x0 + 5 * 2**t, t)[1] == y + 5 * 3**d
                fails += not ok
                seen.add(x0)
            cells += 1
            want = {x for x in range(1, 2**t, 2) if len(word(x, t)[0]) == d}
            fails += seen != want
    print(f"(b) bijection behind (3), t<={tmax}: cells={cells} failures={fails}")


def bump(s: float) -> float:
    if s <= 0.5 or s >= 1.0:
        return 0.0
    return math.exp(-1.0 / ((s - 0.5) * (1.0 - s)))


_NQ = 200000
BUMP_MASS = sum(bump(0.5 + (i + 0.5) / _NQ * 0.5) for i in range(_NQ)) * 0.5 / _NQ


def w(s: float) -> float:
    return bump(s) / BUMP_MASS


def check_cells(rmax: int = 20, ks: tuple[int, ...] = (1, 2, 3, 4)) -> None:
    """(c) S(r,k) = sum_d |2^{-r-1} sum_{x odd, J_{r+k}(x)=d} w(x/2^{r+1}) F_{r+k}(x)|."""
    print("(c) cell sums in (5): S = sum_d |cell|; U = unsigned weight; random-sign scale ~ 2^{-r/2}")
    for r in range(8, rmax + 1, 2):
        lo, hi = 2**r, 2 ** (r + 1)
        row = []
        unsigned = 0.0
        for k in ks:
            cell: dict[int, float] = {}
            unsigned = 0.0
            for x in range(lo + 1, hi, 2):
                wt = w(x / hi) / hi
                if wt == 0.0:
                    continue
                pos, y = word(x, r + k)
                cell[len(pos)] = cell.get(len(pos), 0.0) + (wt if y % 2 == 0 else -wt)
                unsigned += wt
            row.append(f"k={k}: {sum(abs(v) for v in cell.values()):.2e}")
        print(f"    r={r:2d} U={unsigned:.3f} 2^(-r/2)={2 ** (-r / 2):.1e}  " + "  ".join(row))


def check_prefix(zmax: int = 200000) -> None:
    """(d) universal 2^{l-2J} <= z, and strict T^l z <= z (10/3)^J 2^{-l} before the orbit hits 1."""
    univ_fail = 0
    strict_fail = 0
    mut_witness = None
    for z in range(2, zmax + 1):
        x, J, l = z, 0, 0
        while True:
            if 2**l > z * 4**J:
                univ_fail += 1
            if 3**J * 2**l * x > z * 10**J:
                strict_fail += 1
            if mut_witness is None and 10**J * 2**l * x > z * 33**J:
                mut_witness = (z, l, J, x)
            if x == 1:
                break
            J += x % 2
            x = T(x)
            l += 1
    print(f"(d) 2<=z<={zmax}, l up to first hit of 1: universal failures={univ_fail}; "
          f"strict (10/3) failures={strict_fail}")
    print(f"    negative control 10/3 -> 33/10 must fail: first witness (z,l,J,T^l z)={mut_witness}")


def constants() -> None:
    delta = 2 / math.log2(10 / 3) - 1
    gamma = 1 - math.log2(3) / 2
    b = 1 / gamma - 1
    print(f"(e) delta={delta:.6f}  gamma={gamma:.6f}  b={b:.6f}  1/b={1 / b:.4f}")
    print(f"    1/(2b)={1 / (2 * b):.6f}  1/(4b)={1 / (4 * b):.6f}  delta/(4b)={delta / (4 * b):.6f}  "
          f"delta/(8b)={delta / (8 * b):.6f}  delta/2={delta / 2:.6f}")
    for H in (10**3, 10**5):
        s = sum(max(H - b * r, 0.0) for r in range(1, H + 1)) / H**2
        print(f"    H={H}: H^-2 sum_r (H-br)_+ = {s:.6f}")


def check_G(nmax: int = 9, cs: tuple[int, ...] = (1, 5, 7, 11)) -> None:
    """(f) sqrt(pi n) A_{2n}(c 3^n) vs sqrt(pi n) A_{2n}(3c 3^n): G_c vs G_{3c} at finite n."""
    print("(f) finite-n proxies for G_c | G_3c")
    for n in range(4, nmax + 1):
        t = 2 * n
        M = 2 ** (t + 1)
        F = [1 if word(y, t)[1] % 2 == 0 else -1 for y in range(M)]
        out = []
        for c in cs:
            vals = []
            for f in (c * 3**n, 3 * c * 3**n):
                fr = f % M
                s = sum(F[y] * cmath.exp(-2j * math.pi * fr * y / M) for y in range(M)) / M
                vals.append(math.sqrt(math.pi * n) * s)
            out.append(f"c={c}: {vals[0].real:+.3f}{vals[0].imag:+.3f}i|{vals[1].real:+.3f}{vals[1].imag:+.3f}i")
        print(f"    n={n}: " + "; ".join(out))


if __name__ == "__main__":
    check_antisymmetry()
    check_bijection()
    constants()
    check_prefix()
    check_cells()
    if "--g" in sys.argv:
        check_G()
