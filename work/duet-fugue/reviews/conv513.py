"""Checks for n-513d7060ef (own stdlib code)."""
from fractions import Fraction as Fr
from itertools import product
from math import log
# quarter bound: four nonconstant dyadic powers, exponents 0..20
cnt = 0; worst = Fr(10)
for e in product(range(21), repeat=4):
    if len(set(e)) == 1: continue
    f = [2**x for x in e]; cnt += 1
    m = max(abs(f[0]-2*f[1]+f[2]), abs(f[1]-2*f[2]+f[3]))
    worst = min(worst, Fr(m, max(f)))
print('quadruples', cnt, 'min ratio', worst)
# peak constants
b = Fr(1)
for a, c in [(b/2, b/2), (b/2, b/4), (b/2, b/8), (b/4, b/4)]:
    print('a,c', a, c, 'a+c<=5b/7', a+c <= 5*b/7, '(2b-a-c)/3', (2*b-a-c)/3, 'need', (b+a+c)/4)
# period constant
K0 = next(K for K in range(2, 200) if 4*log(2)/3*2**(5/K) < 1)
print('4ln2/3 =', 4*log(2)/3, ' bound < 1 from K =', K0)
