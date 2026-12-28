"""Checks for n-841392faeb (own stdlib code)."""
from math import log2
def nu(y): return (y & -y).bit_length() - 1
def T(y): return (3*y + 1)//2 if y & 1 else y//2
odds = list(range(1, 1024, 2))
pairs = rows = bad = 0
for ia, a in enumerate(odds):
    for b in odds[ia+1:]:
        pairs += 1
        t = nu(b - a)
        xa, xb = a, b; j = 0
        for p in range(t):
            if (xa & 1) != (xb & 1): bad += 1; break
            if xa & 1:
                rows += 1
                if (2**p)*(xb - xa) != 3**j*(b - a): bad += 1
                j += 1
            xa, xb = T(xa), T(xb)
        rows += 1  # terminal row
        if (2**t)*(xb - xa) != 3**j*(b - a): bad += 1
        if (xa & 1) == (xb & 1): bad += 1     # parity split at date t
        if nu(xa) == nu(xb): bad += 1         # unlike terminal valuations
print('pairs', pairs, 'rows', rows, 'failures', bad)
print('(3/2)^.75N exponent', .75*log2(1.5), '< .44;  .95*1.04 =', .95*1.04, ' 3^75<2^119', 3**75 < 2**119)
print('loss exponents', .993+.001+.001+.002, .960001+.03+.007+.001, .960001+.007+.001)
