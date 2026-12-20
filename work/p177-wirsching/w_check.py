"""Cross-check: Dingus142's W(Y) equals the sum of Wirsching's Haar-averaged Elka counts
ebar_l(k) = C(k+l,l)/(2*3^(l-1)) over the ratio region 2^(l+k) <= Y*3^l, times 2/3
(ebar is normalised on Z_3^x, W on Z_3).  Exact rationals."""
from fractions import Fraction
from math import comb, log2


def flog2(num: int, den: int) -> int:
    """floor(log2(num/den)) exactly for positive integers."""
    e = num.bit_length() - den.bit_length()
    while (den << e if e >= 0 else den) > (num if e >= 0 else num << -e):
        e -= 1
    while (den << (e + 1) if e + 1 >= 0 else den) <= (num if e + 1 >= 0 else num << -(e + 1)):
        e += 1
    return e


def W(yn: int, yd: int, kmax: int = 2000) -> float:
    s = Fraction(0)
    for k in range(kmax):
        L = flog2(yn * 3**k, yd)
        if L + 1 < k + 1:
            continue
        s += Fraction(comb(L + 1, k + 1), 3**k)
    return float(s)


def wirsching_sum(yn: int, yd: int, lmax: int = 2000) -> float:
    s = Fraction(0)
    for l in range(lmax):  # l = number of odd (T1) steps
        L = flog2(yn * 3**l, yd)  # max total length l+k
        for k in range(0, L - l + 1):
            s += Fraction(comb(k + l, l)) * Fraction(1, 3**l)  # = (2/3)*ebar_l(k) for l>=1
    return float(s)


for name, yn, yd in [("Y=1", 1, 1), ("Y=2^10", 2**10, 1), ("Y=3^42/2^40", 3**42, 2**40)]:
    w = W(yn, yd, 400)
    print(name, "W =", w, "W/Y =", w * yd / yn)
    if name != "Y=3^42/2^40":
        ws = wirsching_sum(yn, yd, 400)
        print("   sum_l sum_k C(k+l,l)/3^l = (2/3)*sum ebar:", ws)
