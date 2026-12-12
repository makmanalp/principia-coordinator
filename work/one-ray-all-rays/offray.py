#!/usr/bin/env python3
"""(a) The complement of physical ray 40 inside {B = 82+576u, u >= 0} as 38 explicit rays + 1 point.
Ray 40: B = 27023769890578 + 2^30*3^9*R  <=>  u = U40 + M*R, M = 2^24*3^7.  Exact integers, stdlib."""
from fractions import Fraction as Fr
import random
B40, S40 = 27023769890578, 21134460321792
assert S40 == 2**30 * 3**9 and (B40-82) % 576 == 0 and S40 % 576 == 0
U40, M = (B40-82)//576, S40//576
assert M == 2**24 * 3**7
rho = U40 % M
assert U40 == rho + M            # exactly one point of the class u = rho mod M lies below the ray
rays = []                        # (index, residue, modulus): u = residue mod modulus
for k in range(1, 25):
    rays.append((('2', k), (rho + 2**(k-1)) % 2**k, 2**k))
for m in range(1, 8):
    for e in (1, 2):
        mod = 2**24 * 3**m
        rays.append((('3', m, e), (rho + e * 2**24 * 3**(m-1)) % mod, mod))
assert len(rays) == 38
assert sum(Fr(1, r[2]) for r in rays) == 1 - Fr(1, M)          # exact mass
def where(u):
    hit = [r[0] for r in rays if u % r[2] == r[1]]
    onray = (u % M == rho)
    assert len(hit) == (0 if onray else 1), u                    # disjoint and exhaustive
    return hit
random.seed(1)
for _ in range(200000): where(random.randrange(0, 10**13))
for R in range(-1, 50): assert where(U40 + M*R) == []
for idx, r, mod in rays:
    print(idx, 'B = %d + %d*n' % (82+576*r, 576*mod), 'u mod 4 =', r % 4 if mod % 4 == 0 else 'mixed')
print('point: B =', 82+576*rho, '(u = rho = %d, the R = -1 point of the ray-40 class)' % rho)
print('U40 mod 4 =', U40 % 4, '(h = 2u = 6 mod 8)')
