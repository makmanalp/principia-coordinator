"""Check: wnest's wall point nu = -3^-Gamma (row 314, height a) is Phi(-m) for the SMALLEST m >= 1
with 3m = 1 + 2^(a+4) (mod 2^(a+5)), i.e. the simplest -1 point of U with n odd (BL96 (1.5))."""
from fractions import Fraction as F
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from phiwalls import T, fate
for a in range(1, 26):
    G = (a + 3) // 2
    nu = F(-1, 3**G); u = 1 + 2**(a+4) * nu
    bits = []; x = u
    while x != -1:
        bits.append(x.numerator % 2); x = T(x)
    k = len(bits)
    m = 2**k - sum(b << i for i, b in enumerate(bits))       # Phi^{-1}(u) = -m
    mod = 2**(a+5); m0 = ((1 + 2**(a+4)) * pow(3, -1, mod)) % mod
    print(a, 'm =', m, 'minimal:', m == m0, 'L fate', fate(1 + 2**a * nu), 'steps to -1:', k)
