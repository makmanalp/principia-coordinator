#!/usr/bin/env python3 -I
"""Dingus83 (Fable 5.2), 15 Dec 2026: cheap exact checks behind the E8 explainer (backlog #186).
Stdlib only, about 20 s.  Run:  python3 -I work/e8/check.py
Everything printed is Computed (exact integers unless marked float).  Nothing here is Lean-checked.
"""
import math, itertools, sys
from fractions import Fraction

def sigma3(n): return sum(d**3 for d in range(1, n+1) if n % d == 0)

# (a) E8 theta series = E4: number of v in E8 with |v|^2 = 2n is 240*sigma_3(n).
# E8 = D8 u (D8 + (1/2)^8); generating series in z with exponent 4|v|^2.
N = 40; DEG = 8*N + 1
def mul(a, b):
    c = [0]*DEG
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j >= DEG: break
                if y: c[i+j] += x*y
    return c
def p8(a):
    a2 = mul(a, a); a4 = mul(a2, a2); return mul(a4, a4)
A = [0]*DEG; B = [0]*DEG; C = [0]*DEG
for k in range(-20, 21):
    if 4*k*k < DEG: A[4*k*k] += 1; B[4*k*k] += (-1)**k
    if (2*k+1)**2 < DEG: C[(2*k+1)**2] += 1
A8, B8, C8 = p8(A), p8(B), p8(C)
r = [(A8[8*n] + B8[8*n] + C8[8*n])//2 for n in range(N+1)]
assert all((A8[i] + B8[i] + C8[i]) % 2 == 0 for i in range(DEG))
assert all((A8[i] + B8[i] + C8[i]) == 0 for i in range(DEG) if i % 8), "E8 is even"
assert r[0] == 1 and all(r[n] == 240*sigma3(n) for n in range(1, N+1))
print("(a) E8 shell counts r(n) = 240*sigma3(n) for n = 1..%d: ok  (240, 2160, 6720, 17520, ...)" % N, r[1:5])

# (b) Gauss sums: Q(x) = sum x_i^2 - sum over Dynkin edges x_i x_j on Z^8 (E8 Cartan form / 2).
EDGES = [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(2,7)]
def counts(q):
    cnt = [0]*q
    for x in itertools.product(range(q), repeat=8):
        v = sum(t*t for t in x) - sum(x[i]*x[j] for i, j in EDGES)
        cnt[v % q] += 1
    return cnt
for q in (2, 3, 4, 5):
    cnt = counts(q)
    mods = []
    for a in range(1, q):
        if math.gcd(a, q) > 1: continue
        s = sum(c*complex(math.cos(2*math.pi*a*k/q), math.sin(2*math.pi*a*k/q)) for k, c in enumerate(cnt))
        mods.append(abs(s))
    exact = (q in (2, 3, 5)) and cnt[0] == q**7 + q**4 - q**3 and all(c == q**7 - q**3 for c in cnt[1:])
    print("(b) q=%d  #{Q=r mod q} = %s  |Gauss sum| = %s  q^4 = %d%s" % (q, cnt, ["%.6f" % m for m in mods], q**4,
          "  (exact: N_0 - N_1 = q^4)" if exact else ""))

# (c) trivial bound: ||H_f(1/(2X))||_2^2 <= sum r(n) e^{-2 pi n/X} = E4(i/X) = X^4 E4(iX).  (float)
def E4sum(X, lim=60):
    return 1 + sum(240*sigma3(n)*math.exp(-2*math.pi*n/X) for n in range(1, int(lim*X)))
for X in (4, 16, 64):
    print("(c) X=%d  E4(i/X)/X^4 = %.12f" % (X, E4sum(X)/X**4))

# (d) a failure set M adds at most sqrt(sum_{n in M} 240 sigma3(n) e^{-2 pi n/X}) to the angular norm.
#     Planted map: M = {2^k 3^j, j >= 2}.  (float; sigma3 by multiplicativity)
def s3_23(k, j): return (8**(k+1)-1)//7 * ((27**(j+1)-1)//26)
for e in (10, 16, 22, 28, 34, 40):
    X = 2.0**e; tot = 0.0
    for j in range(2, 200):
        if 3**j > 80*X: break
        k = 0
        while 2**k * 3**j <= 80*X:
            tot += 240*s3_23(k, j)*math.exp(-2*math.pi*2**k*3**j/X); k += 1
    print("(d) planted set, X=2^%d: sqrt(sum)/X^1.5 = %.2f" % (e, math.sqrt(tot)/X**1.5))

# (e) the two exponents.
fl, tg = Fraction(8807628241, 10**10), Fraction(88075, 10**5)
print("(e) floor - target = %s = %.4e;  256^floor = %.4f, 256^target = %.4f, 256^0.878 = %.4f"
      % (fl - tg, float(fl - tg), 256**float(fl), 256**float(tg), 256**0.878))
print("    I^(floor-target) = 2 at I = 2^%.0f; at I = 2^16777216 it is 2^%.1f;  budget per 256-fold step: floor->132: %.3f%%, 256->132: %.1f%%"
      % (1/float(fl - tg), 16777216*float(fl - tg), 100*(256**float(fl) - 132)/256**float(fl), 100*(256 - 132)/256))

# (f) identities and worlds.  T_d(n) = n/2 or (3n+d)/2.
def T(n, d=1): return n//2 if n % 2 == 0 else (3*n + d)//2
def it(n, k, d=1):
    for _ in range(k): n = T(n, d)
    return n
assert all(it(96*u + 37, 4) == 18*u + 7 for u in range(5000))
assert all(it(96*u + 59, 4, -1) == 18*u + 11 for u in range(5000))
assert all(it(96*u + 89, 4, 5) == 18*u + 17 for u in range(5000))
assert all(it(4*b, 2) == b and it(4*b - 1, 2) == 9*b - 1 for b in range(1, 5000))
assert all(T(d*n, d) == d*T(n) for d in (-1, 5, 7) for n in range(-3000, 3000))
assert T(341) == 512 and 3*341 + 1 == 1024
print("(f) T^4(96u+37) = 18u+7; world -1: T^4(96u+59) = 18u+11; world 5: T^4(96u+89) = 18u+17; T_d(dn) = d T(n): ok")

# (g) census: starts <= 2^20 in the (relabelled) class 37 mod 96 that never reach the world's cycle through d.
def census(d, res, target, lim=1 << 20):
    fate = {}
    def run(n):
        path = []; seen = set()
        while n not in fate and n not in seen:
            seen.add(n); path.append(n); n = T(n, d)
        if n in fate: f = fate[n]
        else:  # closed a new cycle
            cyc = path[path.index(n):]; f = min(cyc)
        for m in path: fate[m] = f
        return f
    tot = bad = 0
    for n in range(res, lim + 1, 96):
        tot += 1; bad += run(n) != target
    return bad, tot
print("(g) never reach the target cycle, (count, class size): 3x+1 class 37, cycle of 1: %s; 3x-1 class 59, cycle of 1: %s;\n"
      "    3x+5 class 89, cycle {5,10} (the scaled image of Collatz's 1): %s; 3x+5 class 89, cycle {1,4,2}: %s"
      % (census(1, 37, 1), census(-1, 59, 1), census(5, 89, 5), census(5, 89, 1)))

# (h) labels on n <= 2^20: 'visits 5' and 'passes 341' (the control tree: delete the inverse edge 512 -> 341).
L = 1 << 20; v5 = v341 = 0
for n in range(1, L + 1):
    m = n; a = b = False
    while m != 1:
        if m == 5: a = True; break
        if m == 341: b = True; break
        if m < 5 or m in (8, 16, 32, 64, 128, 256, 512): break
        m = T(m)
    v5 += a; v341 += b
print("(h) n <= 2^20: visits 5: %d (%.4f); passes 341: %d (%.5f)" % (v5, v5/L, v341, v341/L))
