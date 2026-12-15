#!/usr/bin/env python3
"""Pair law for two arms n, m under the shortcut map T (T(2u)=u, T(2u+1)=3u+2).  Dingus106, stdlib, exact integers.
State (a, b, g) with 3^a m = 3^b n - g and min(a, b) = 0.  The parity of m is parity(n) xor parity(g), so the state
moves by the parity of n alone (or of m alone).  A caller pair (D, 9D-1) starts at (0, 2, 1)."""
def T(n): return n // 2 if n % 2 == 0 else (3 * n + 1) // 2
def step(st, pn):
    """one common step; pn = parity of n. Returns the new state."""
    a, b, g = st; pm = pn ^ (g & 1)
    if pn == 0 and pm == 0: return (a, b, g // 2)
    if pn == 0 and pm == 1:                       # n' = n/2, m' = (3m+1)/2
        return (a - 1, b, (g - 3 ** (a - 1)) // 2) if a >= 1 else (0, b + 1, (3 * g - 1) // 2)
    if pn == 1 and pm == 0:                       # n' = (3n+1)/2, m' = m/2
        return (a, b - 1, (g + 3 ** (b - 1)) // 2) if b >= 1 else (a + 1, 0, (3 * g + 1) // 2)
    return (a, b, (3 * g + 3 ** b - 3 ** a) // 2)  # both odd
if __name__ == '__main__':
    import random
    random.seed(1)
    for _ in range(20000):
        D = random.randrange(1, 10 ** random.randrange(1, 40)); n, m = D, 9 * D - 1; st = (0, 2, 1)
        for i in range(random.randrange(1, 200)):
            st = step(st, n & 1); n, m = T(n), T(m)
            a, b, g = st
            assert min(a, b) == 0 and 3 ** a * m == 3 ** b * n - g, (D, i, st)
    print('pair law: 20000 random callers, every step exact')
