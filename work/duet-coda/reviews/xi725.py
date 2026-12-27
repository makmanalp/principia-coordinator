"""Replay of the 725 comparisons, n-7abd742dfe p.27 (own code)."""
from math import comb
from decimal import Decimal as mpf, getcontext
getcontext().prec = 60
LN2 = mpf(2).ln()
def power(a, x): return (mpf(x) * mpf(a).ln()).exp()
def log(a, base=None): return mpf(a).ln() / (mpf(base).ln() if base else 1)
e = mpf(1).exp()
class _M:
    @staticmethod
    def nstr(x, n): return format(mpf(x), '.%dg' % n)
mp = _M()
worst = None
for t in range(75, 800):
    b = t // 400
    H = mpf("0.632") * t + 2
    C = mpf(20 * t) if t < 400 else mpf(40 * (t + 1 + 24 * comb(t + 3, 3)))
    expo = mpf("0.108") * t - max(mpf(36), mpf("0.197") * (t - 6))
    lhs = mpf("1e-6") + (1 + H / (b + 1)) / 256 + C * power(2, expo)
    if worst is None or lhs > worst[1]:
        worst = (t, lhs)
    assert lhs < 1, (t, lhs)
print("725 ok; worst t =", worst[0], "lhs =", mp.nstr(worst[1], 12))
# G_b formula at b=1 equals C_t (t>=400)
t = 500
assert sum(24**j * comb(t + 2*j + 1, 2*j + 1) for j in range(2)) * 40 == 40 * (t + 1 + 24 * comb(t + 3, 3))
# t<400 note: 20 t 2^{.108t} below .071 q via monotone comparison at u=36, t<T=6+5.054u
u = mpf(36); T = 6 + mpf("5.054") * u
print("20T 2^(.108T-u) at u=36:", mp.nstr(20 * T * power(2, mpf("0.108") * T - u), 8))
print("15T 2^(.108T-u) at u=36:", mp.nstr(15 * T * power(2, mpf("0.108") * T - u), 8))
print("log2 q lower slope 1/5.054 =", mp.nstr(1 / mpf("5.054"), 8))
# t>=800 tail
print("e*161 =", mp.nstr(e * 161, 8), "< 512")
print("2^(.108+22.5/400) =", mp.nstr(power(2, mpf("0.108") + mpf("22.5") / 400), 8), "exponent", mp.nstr(mpf("0.108") + mpf("22.5")/400, 8))
print(".17925 - .197 =", mpf("0.17925") - mpf("0.197"), " ; 40*2^(-.01775*800+1.182)=", mp.nstr(40 * power(2, -mpf("0.01775") * 800 + mpf("1.182")), 8))
print("(1+.632*400+2/3)/256 + .005001 =", mp.nstr((1 + mpf("0.632") * 400 + mpf(2) / 3) / 256 + mpf("0.005001"), 10))
# H(t): 3^l < 2^(t+3) => l < (t+3)/log2 3
print("1/log2(3) =", mp.nstr(1 / (log(3) / log(2)), 8), " 3/log2 3 =", mp.nstr(3 / (log(3) / log(2)), 8))
# c < .108 e + 1/2: 2 - 3/theta
th = log(3) / log(2)
print("2-3/theta =", mp.nstr(2 - 3 / th, 8), " (3/theta)*log2(32/27) =", mp.nstr((3 / th) * log(mpf(32) / 27, 2), 8))
# Joining slopes
from fractions import Fraction as F
s = F(729, 256)
for _ in range(2): s *= F(243, 256)
print("two C from 729/256:", s, s == F(43046721, 16777216), F(9, 4) <= s < F(8, 3))
s = F(1024, 243)
for _ in range(4): s /= F(9, 8)
print("four inverse A from 1024/243:", s, s == F(4194304, 1594323), F(9, 4) <= s < F(8, 3))
print("q >= 72057431991 > 2^36:", 72057431991 > 2**36)
