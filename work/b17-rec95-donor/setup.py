#!/usr/bin/env python3
"""Step 1: verify the B17 record 95 short-exception heads. Pandoro107, stdlib, exact integers.
Map T(2u)=u, T(2u+1)=3u+2 (=(3n+1)/2 on odd n)."""
import random
from math import log2
S0, S1 = 52901429920393701682, 67390312367240773632
L0, L1 = 13091596224496118, 16677181699666569
def T(n): return n // 2 if n % 2 == 0 else (3 * n + 1) // 2
def Tk(n, k):
    for _ in range(k): n = T(n)
    return n
def fwd(a, b, k):
    """T^k on the form a + b*k (needs 2^k | b); returns form and odd count"""
    o = 0
    for _ in range(k):
        assert b % 2 == 0
        if a % 2 == 0: a, b = a // 2, b // 2
        else: a, b = (3 * a + 1) // 2, 3 * b // 2; o += 1
    return a, b, o
def v(n, p):
    e = 0
    while n % p == 0: n //= p; e += 1
    return e
print('S1 = 2^%d * 3^%d * %d' % (v(S1, 2), v(S1, 3), S1 // 2**v(S1, 2) // 3**v(S1, 3)))
print('L1 = 3^%d * %d' % (v(L1, 3), L1 // 3**v(L1, 3)))
a, b, o = fwd(S0, S1, 31); print('T^31 S      =', a, '+', b, 'k  odd steps', o, ' == L ?', (a, b) == (L0, L1))
a2, b2, o2 = fwd(9 * S0 - 1, 9 * S1, 31); print('T^31 (9S-1) =', a2, '+', b2, 'k  odd steps', o2, ' == 81L-44 ?', (a2, b2) == (81 * L0 - 44, 81 * L1))
# clock 32: does the parity still agree?
print('L0 parity', L0 % 2, ' L1 odd: parity of L depends on k; 81L-44 parity = L parity')
random.seed(95)
ok = 0
for _ in range(20):
    k = random.randrange(0, 10**30)
    S = S0 + S1 * k
    assert Tk(S, 31) == L0 + L1 * k and Tk(9 * S - 1, 31) == 81 * (L0 + L1 * k) - 44
    ok += 1
print('random k up to 1e30: %d/20 exact' % ok)
for r in (0, 2):
    X0 = L0 + r * L1; print('line k=3w+%d: S = %d + %d w ; L = %d + 3^35 w ; y = 81L-44' % (r, S0 + r * S1, 3 * S1, X0))
