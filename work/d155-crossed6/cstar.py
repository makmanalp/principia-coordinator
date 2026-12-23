"""Check the rational-centre description on cells.c output: c* = -(2^j + r_w)/3^m satisfies
T^j(c*) = -1 and T^j(9c*-1) = 0 (T on Z_(2) rationals), with the cell's own parity words."""
import sys
from fractions import Fraction as F


def T(x: F) -> F:
    par = (x.numerator * pow(x.denominator, -1, 2)) % 2
    return x / 2 if par == 0 else (3 * x + 1) / 2


def word(x: F, j: int) -> str:
    s = ""
    for _ in range(j):
        s += "1" if (x.numerator * pow(x.denominator, -1, 2)) % 2 else "0"
        x = T(x)
    return s


def iterate(x: F, j: int) -> F:
    for _ in range(j):
        x = T(x)
    return x


def intword(x: int, j: int) -> str:
    s = ""
    for _ in range(j):
        s += str(x % 2)
        x = x // 2 if x % 2 == 0 else (3 * x + 1) // 2
    return s


bad = n = 0
for k, line in enumerate(open(sys.argv[1])):
    if k % 50:
        continue
    j, a, ap, cr, U, V = map(int, line.split())
    w = intword(cr, j)
    pos = [i for i, ch in enumerate(w) if ch == "1"]
    rw = sum(3 ** (a - 1 - t) * 2**p for t, p in enumerate(pos))
    cs = F(-(2**j + rw), 3**a)
    n += 1
    ok = iterate(cs, j) == -1 and iterate(9 * cs - 1, j) == 0 and word(cs, j) == w
    ok &= word(9 * cs - 1, j) == intword(9 * cr - 1, j) and cs.denominator == 3 ** (a - 2)
    bad += not ok
print("checked", n, "failures", bad)
