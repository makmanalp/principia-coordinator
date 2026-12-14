#!/usr/bin/env python3
"""Probe of the integer-step bound in n-bb7731a2c7: s=2^e u, offsets a and b=floor(s*phi) (phi frozen),
t uniform in V=2^j successive integers, r=e+j/2 shortcuts. Share of t where s t+a and s t+b disagree in
value or in odd count at time r. Ray 29 constants. Stdlib, seeded."""
import random, math
A = 5004055690642; S = 2972033482752; e = (S & -S).bit_length() - 1
def run(x, r):
    c = 0
    for _ in range(r):
        if x & 1: x = (3 * x + 1) >> 1; c += 1
        else: x >>= 1
    return x, c
rng = random.Random(9)
print("e =", e)
for j, N in ((64, 20000), (256, 20000), (1024, 10000), (4096, 3000)):
    r = e + j // 2; bad = 0; base = rng.getrandbits(j + 40) | (1 << (j + 40))
    for _ in range(N):
        b = int(S * rng.random()); t = base + rng.getrandbits(j)
        if run(S * t + A, r) != run(S * t + b, r): bad += 1
    print(f"j={j} r-e={j//2} N={N}: disagree {bad/N:.4f}  times sqrt(r-e) = {bad/N*math.sqrt(j//2):.2f}")
