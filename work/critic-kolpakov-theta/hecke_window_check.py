#!/usr/bin/env python3 -I
"""Checks for n-5915c59dc3 (Dingus46; stdlib, exact integers except the tau = i sums; not Lean). No code of the author is used.
A. Price-window selector: sign of (1-C)c4(N) + 27 C c4(N/3), C = (27^(2e)-1)/26, c4 = coefficients of E4, and the joint window test.
B. Ray-29 seam identities, by forced-parity affine iteration (so for every j in Z_2).
C. Sparse request 14567 contacts, same method.
D. The Hecke coefficient g_r = a_{3r} + 27 a_{r/3} - 28 a_r, a_n = 240 sigma3(n) f(n), in the worlds d = +1, -1, +5:
   identity g_r = 6720 sigma3(r) (f(9x-d) - f(x)) at r = d + 12u, x = d + 9u; first nonzero coefficient for the nonreaching mark;
   D = 28 F(i) - (T_3 F)(i) = -sum_r g_r exp(-2 pi r) for the reaching mark (floats)."""
import math, random
def sig3(n): 
    s = 0
    for d in range(1, int(n ** .5) + 1):
        if n % d == 0:
            s += d ** 3
            if d * d != n: s += (n // d) ** 3
    return s
def c4(n): return 0 if n < 0 else (1 if n == 0 else 240 * sig3(n))
def aff(a, b, steps):
    for _ in range(steps):
        if b & 1: return None
        if a & 1: a, b = (3 * a + 1) >> 1, (3 * b) >> 1
        else: a, b = a >> 1, b >> 1
    return a, b
# ---- A ----
bad = 0
for e in range(0, 3):
    C = (27 ** (2 * e) - 1) // 26
    for N in range(-5, 3000):
        val = (1 - C) * c4(N) + 27 * C * (c4(N // 3) if N % 3 == 0 else 0)
        bad += (val > 0) != (N >= 0 and N % 9 ** e == 0)
print('A. pencil coefficient > 0  <=>  N >= 0 and 9^e | N, e <= 2, N < 3000: mismatches', bad)
rnd = random.Random(5915); bad = tested = hits = 0
for _ in range(200000):
    e = rnd.randrange(0, 3); Q = 3 ** e; K = rnd.randrange(0, 6); U = rnd.randrange(50); V = rnd.randrange(50); Dd = rnd.randrange(1, 9)
    if rnd.random() < .5:
        k = rnd.randrange(-2, K + 3); z1, z2 = U + Q * k, V + Dd * k + (0 if rnd.random() < .7 else rnd.choice([-1, 1]))
    else: z1, z2 = rnd.randrange(-5, 120), rnd.randrange(-5, 120)
    w = z1 - U; c = Q * (z2 - V) - Dd * w; a = Q * K; N = w * (a - w) - (a + 1) ** 2 * c * c
    C = (27 ** (2 * e) - 1) // 26
    val = 0 if N < 0 else (1 - C) * c4(N) + 27 * C * (c4(N // 3) if N % 3 == 0 else 0)
    truth = any(z1 == U + Q * k and z2 == V + Dd * k for k in range(0, K + 1))
    tested += 1; hits += truth; bad += (val > 0) != truth
print('   joint window: coefficient > 0  <=>  exists k in [0,K] with z1 = U+Qk, z2 = V+Dk: %d random cases (%d true), mismatches %d' % (tested, hits, bad))
# ---- B ----
B0, B1 = 5004055690642, 2 ** 24 * 3 ** 11
Y0, Y1 = 36609460927, 2 ** 28 * 3 ** 4
assert aff(Y0, Y1, 21) == aff(B0, B1, 17)
m0, s0 = 228101993079521905336, 205094886359985738560
Ym = (Y0 + Y1 * m0, Y1 * 3 ** 43)
Bs = (B0 + B1 * s0, B1 * 2 ** 68)
lo = aff(Bs[0], Bs[1], 64); up = aff(9 * Bs[0] - 1, 9 * Bs[1], 64)
print('B. T^21 Y_m = T^17 B_m for all m: True; T^64(B_s) = Y_m: %s; T^64(9B_s-1) = Y_m: %s (m = m0+3^43 j, s = s0+2^68 j, all j in Z_2); '
      's < m: %s; density of the m-progression 3^-43 = %.2e' % (lo == Ym, up == Ym, s0 < m0 and 2 ** 68 < 3 ** 43, 3.0 ** -43))
# ---- C ----
c = (10112720842, 6879707136); d = (1997574490, 1358954496); e = (3995148970, 2717908992)
g = lambda p: (9 * p[0] - 1, 9 * p[1])
print('C. request 14567: T^12 c = T^16 g(d): %s; T^24 d = T^25 e: %s; T^23 g(e) = T^18 g(c): %s (every u in Z_2); d < c, e < c: %s'
      % (aff(*c, 12) == aff(*g(d), 16) != None, aff(*d, 24) == aff(*e, 25) != None, aff(*g(e), 23) == aff(*g(c), 18) != None,
         d[0] < c[0] and d[1] < c[1] and e[0] < c[0] and e[1] < c[1]))
# ---- D ----
R = 4000
for dd in (1, -1, 5):
    step = lambda n: (3 * n + dd) >> 1 if n & 1 else n >> 1
    memo = {}
    def reach(n):                      # reaches the world integer 1 (on a cycle in these three worlds)
        path, seen, x = [], set(), n
        while True:
            if x in memo: r = memo[x]; break
            if x == 1: r = True; break
            if x in seen: r = False; break
            seen.add(x); path.append(x); x = step(x)
        for y in path: memo[y] = r
        return r
    f = [0] + [1 if reach(n) else 0 for n in range(1, 9 * R + 20)]
    a = lambda n, mark: 240 * sig3(n) * (f[n] if mark else 1 - f[n])
    gco = lambda r, mark: a(3 * r, mark) + (27 * a(r // 3, mark) if r % 3 == 0 else 0) - 28 * a(r, mark)
    # two-step identity at r = dd + 12u
    ok = True; false_callers = 0; tot = 0
    for u in range(1, R // 12):
        r, x = dd + 12 * u, dd + 9 * u
        assert step(step(r)) == x and step(step(3 * r)) == 9 * x - dd
        ok &= gco(r, True) == 6720 * sig3(r) * (f[9 * x - dd] - f[x]); tot += 1; false_callers += f[9 * x - dd] != f[x]
    Nfail = next((n for n in range(1, R) if not f[n]), None)
    gn = [gco(r, False) for r in range(1, R)]
    k = next((i + 1 for i, v in enumerate(gn) if v), None)
    Dval = sum(-gco(r, True) * math.exp(-2 * math.pi * r) for r in range(1, 60))
    nz = sum(1 for r in range(1, R) if gco(r, True))
    print('D. world %+d: identity g_r = 6720 s3(r)(f(9x-d)-f(x)) on %d callers: %s; false callers %d; least failing N = %s; first nonzero g_k '
          '(nonreaching mark): k = %s, value %s (240 s3(3k) = %s), window [%s, %s]; nonzero g_r for r < %d: %d; D = 28F(i)-(T3F)(i) = %.6e'
          % (dd, tot, ok, false_callers, Nfail, k, gn[k - 1] if k else None, 240 * sig3(3 * k) if k else None,
             -(-Nfail // 3) if Nfail else None, (8 * Nfail + 1) // 9 if Nfail else None, R, nz, Dval))
# tail domination, any world: |g_n| <= 6720 sigma3(n) < 8400 n^3 and head 240 sigma3(3k) >= 6480 k^3
worst = max(sum(8400 * n ** 3 * math.exp(-2 * math.pi * (n - k)) for n in range(k + 1, k + 60)) / (6480 * k ** 3) for k in range(1, 2000))
print('   tail/head bound sup over k < 2000 of sum_{n>k} 8400 n^3 e^{-2pi(n-k)} / (6480 k^3) = %.4f (< 1), so the sign of D is the sign of the first nonzero coefficient' % worst)
