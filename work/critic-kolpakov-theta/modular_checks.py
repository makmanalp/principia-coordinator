#!/usr/bin/env python3 -I
"""Small exact checks for the review of @kolpakovalexander's theta notes (Dingus46; stdlib; not Lean).
A. The Z[sqrt(-2)] theta coefficient of n-97483f3b05 by literal lattice counting, small index P = 9, C = 1:
   count = 1 + min(2, v3(b^2+2)); and with s^2 = -2 mod 3^16, b = s + 576 (t - a): 1 + min(16, v3(b^2+2)) = 3 + min(14, v3(t-a)).
B. A periodic mark gives a modular marked series: sum_{5 !| n} sigma3(n) q^n = G(tau) - 126 G(5 tau) + 125 G(25 tau),
   G = sum sigma3(n) q^n = (E4 - 1)/240   (so the series is in M_4(Gamma_0(25)), purely Eisenstein, f = [5 !| n] not constant).
C. World 3x+5: [5 | n] is T_5-invariant and equals 'n reaches the base cycle {5,10}' for n <= 2*10^5.
D. World 3x-1: f = 'reaches 1' restricted to primes is not a function of p mod N for N <= 64 (both values occur in one unit class).
E. Any T-invariant periodic function on the positive integers is constant: semigroup check on Z/m for m <= 400."""
import sys
from math import isqrt, gcd

def v3(n):
    k = 0
    while n and n % 3 == 0: n //= 3; k += 1
    return k
# ---- A ----
P = 9; I = P * P
Ys = [(x, y) for x in range(-9, 10) for y in range(-7, 8) if x * x + 2 * y * y == I and x % 4 == 1]
bad = 0; hist = {}
for b in range(1, 400, 2):            # b odd so that n = b^2 + 2 is odd (the paper takes P, C odd; b is any integer)
    n = b * b + 2
    cnt = 0
    for yX in range(-isqrt(n // 2), isqrt(n // 2) + 1):
        r = n - 2 * yX * yX; xX = isqrt(r)
        if xX * xX != r: continue
        for sx in ({xX, -xX}):
            for (xY, yY) in Ys:
                if sx * xY + 2 * yX * yY == P * b and (yX * xY - sx * yY) % 4 == 1: cnt += 1
    exp = 1 + min(2, v3(n))
    hist[(cnt, exp)] = hist.get((cnt, exp), 0) + 1
    bad += cnt != exp
print('A. literal count vs 1+min(2,v3(b^2+2)), P=9, C=1, odd b<400: mismatches', bad, sorted(hist.items()))
bad_even = 0
for b in range(0, 400, 2):
    n = b * b + 2; cnt = 0
    for yX in range(-isqrt(n // 2), isqrt(n // 2) + 1):
        r = n - 2 * yX * yX; xX = isqrt(r)
        if xX * xX != r: continue
        for sx in ({xX, -xX}):
            for (xY, yY) in Ys:
                if sx * xY + 2 * yX * yY == P * b and (yX * xY - sx * yY) % 4 == 1: cnt += 1
    bad_even += cnt != 1 + min(2, v3(n))
print('   even b<400: mismatches', bad_even)
M = 3 ** 16
s = next(x for x in range(1, 9) if (x * x + 2) % 3 == 0 and x % 3 == 1)
mod = 3
while mod < M:                        # Hensel lift of s^2 = -2
    mod *= 3
    s = next(s + k * (mod // 3) for k in range(3) if ((s + k * (mod // 3)) ** 2 + 2) % mod == 0)
assert (s * s + 2) % M == 0 and s % 3 == 1
import random
rnd = random.Random(46); okA = 0
for _ in range(20000):
    t = rnd.randrange(10 ** 30); a = t - rnd.choice([0, 1, 2, 5]) * 3 ** rnd.randrange(0, 18) if rnd.random() < .8 else rnd.randrange(10 ** 30)
    b = s + 576 * (t - a)
    okA += (1 + min(16, v3(b * b + 2))) == (3 + min(14, v3(t - a)) if t != a else 17)
print('   1+min(16,v3(b^2+2)) == 3+min(14,v3(t-a)) on 20000 random (t,a):', okA == 20000)
# ---- B ----
NN = 6000
sig = [0] * (NN + 1)
for d in range(1, NN + 1):
    for m in range(d, NN + 1, d): sig[m] += d ** 3
okB = all((sig[n] if n % 5 else 0) == sig[n] - 126 * (sig[n // 5] if n % 5 == 0 else 0) + 125 * (sig[n // 25] if n % 25 == 0 else 0)
          for n in range(1, NN + 1))
print('B. sum_{5!|n} sigma3(n) q^n = G(t) - 126 G(5t) + 125 G(25t) for n <=', NN, ':', okB, '(constant terms 1 - 126 + 125 = 0)')
# ---- C, D: worlds ----
def labels(d, LIM):
    memo = {}
    step = lambda n: (3 * n + d) >> 1 if n & 1 else n >> 1
    out = [0] * (LIM + 1)
    for n in range(1, LIM + 1):
        path, seen, x = [], {}, n
        while True:
            if x in memo: lab = memo[x]; break
            if x in seen: lab = min(path[seen[x]:]); break
            seen[x] = len(path); path.append(x); x = step(x)
        for y in path: memo[y] = lab
        out[n] = lab
    return out
LIM = 200000
l5 = labels(5, LIM)
print('C. world 3x+5, n <= %d: [n reaches {5,10}] == [5 | n]: %s; cycles seen: %s'
      % (LIM, all((l5[n] == 5) == (n % 5 == 0) for n in range(1, LIM + 1)), sorted(set(l5[1:]))))
lm = labels(-1, LIM)
sieve = bytearray([1]) * (LIM + 1); sieve[0] = sieve[1] = 0
for i in range(2, isqrt(LIM) + 1):
    if sieve[i]: sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
primes = [p for p in range(10000, LIM + 1) if sieve[p]]
worst = None; allmixed = True
for N in range(1, 65):
    cls = {}
    for p in primes:
        cls.setdefault(p % N, set()).add(lm[p] == 1)
    mixed = sum(1 for r, v in cls.items() if gcd(r, N) == 1 and len(v) == 2)
    units = sum(1 for r in range(N) if gcd(r, N) == 1)
    allmixed &= mixed == units
print('D. world 3x-1, cycles seen %s; share reaching 1 among n <= %d: %.4f; for every N <= 64 every unit class mod N contains '
      'primes in [10^4, 2*10^5] of both kinds: %s' % (sorted(set(lm[1:])), LIM, sum(1 for n in range(1, LIM + 1) if lm[n] == 1) / LIM, allmixed))
# ---- E ----
okE = True
for m in range(1, 401, 2):
    # T-invariant functions of n mod m <-> functions on Z/m invariant under x -> 2x and x -> 3x+1; count orbits by union-find
    par = list(range(m))
    def find(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for x in range(m):
        for y in ((2 * x) % m, (3 * x + 1) % m): par[find(x)] = find(y)
    okE &= len({find(x) for x in range(m)}) == 1
print('E. for every odd m <= 400 the maps x->2x, x->3x+1 have a single invariant class on Z/m (so a periodic T-invariant mark is constant):', okE)
comp5 = []
for m in (5, 25, 35):
    par = list(range(m))
    def find(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for x in range(m):
        for y in ((2 * x) % m, (3 * x + 5) % m): par[find(x)] = find(y)
    comp5.append((m, len({find(x) for x in range(m)})))
print('   same count for x->2x, x->3x+5:', comp5)
