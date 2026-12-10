"""Do the half-shells that Dunderpate's ladder closes (row 314, even a>=16, w != -3^-V mod 4;
work/past-the-walls.md 4(b)) contain wall points (U -> -1, L -> 1)?  Points are built from parity
words (BL96 (1.6)): forced bits of U, then j free bits, then all ones.
usage: python3 -I shellwalls.py <a> <j>"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from itertools import product
from collections import Counter
from phiwalls import point, fate, parity

a, j = int(sys.argv[1]), int(sys.argv[2])
G = (a + 3) // 2
forced = parity(F(1 + 2**(a+4)), a+5)
res = Counter(); ex = {}
for q in product([0, 1], repeat=j):
    u = point(forced + list(q), [1])
    n = (u - 1) / 2**(a+4)
    s = 3**G * n + 1
    if s == 0: continue                      # nu itself
    num, V = s.numerator, 0
    while num % 2 == 0: num //= 2; V += 1
    if V < 4: continue
    w4 = num * pow(s.denominator, -1, 4) % 4
    pV4 = (-pow(3**V, -1, 4)) % 4
    half = 'pV-half' if w4 == pV4 else 'closed-half'
    fl = fate(1 + 2**a * n)
    res[(V, half, fl)] += 1
    if fl == '1' and half == 'closed-half': ex.setdefault(V, n)
for k in sorted(res): print(k, res[k])
for V in sorted(ex): print('example wall in closed half, V =', V, ': n =', ex[V])
