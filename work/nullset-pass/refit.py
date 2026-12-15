#!/usr/bin/env python3
"""Refit for backlog #179 pass 3, question 4 (Dingus87). Stdlib. Nothing here is Lean-checked.
Which constant is our "undecided share falls 0.9659 per digit" (n-4bab03d960 section 3, work/lit-cantor/MEMO.md)?
 part 1  the two constants as ONE function: M(s) = ((3/2)^s + (1/2)^s)/2  (the s-th moment of the one-step multiplier)
 part 2  DESCENT definition (class undecided at depth d iff 3^k/2^n > 2^-8 for every n <= d): exact DP, rate fit
 part 3  the same pure-descent DP at the V J thresholds 1/324, 1/2916 against the R_d ratios of n-80d9ed8bb8
 part 4  MERGE definition (pair chain (e,D) not absorbed at (0,0) by step h): exact DP check + seeded Monte Carlo, log-log slope
Usage: refit.py [DMAX=400000] [SAMPLES=20000] [HMAX_LOG2=16]"""
import sys, random
from math import log, log2, sqrt, cos, pi, exp
from fractions import Fraction as F
DMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 400000
NS = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
HL = int(sys.argv[3]) if len(sys.argv) > 3 else 16
# ---------- part 1
def M(s): return (1.5**s + 0.5**s) / 2
s_star = log(log(2) / log(1.5)) / log(3)          # M'(s)=0  <=>  3^s = ln2/ln(3/2)
p = log(2) / log(3); H = -(p * log2(p) + (1 - p) * log2(1 - p))
print('part 1  M(s) = ((3/2)^s + (1/2)^s)/2')
print('   s* = %.6f   M(s*) = %.9f   2^(H(log2/log3)-1) = %.9f   (H = %.9f, 2^H = %.9f)' % (s_star, M(s_star), 2**(H - 1), H, 2**H))
print('   M(1/2) = %.9f   cos(15 deg) = %.9f   (sqrt(1/2)+sqrt(3/2))/2 = %.9f' % (M(0.5), cos(pi / 12), (sqrt(.5) + sqrt(1.5)) / 2))
print('   M(1/2) - M(s*) = %.3e ;  M(1/10) = %.6f (the s = 1/10 moment; Petojevic-Tamura quote rho = 0.998684 for their own chain)' % (M(0.5) - M(s_star), M(0.1)))
# ---------- part 2
def descent_exact(j, dmax):
    """exact counts: words of length n with 3^k * 2^j > 2^m for every prefix (m, k)"""
    cur = {0: 1}; out = []
    for n in range(1, dmax + 1):
        nxt = {}
        for k, c in cur.items():
            for kk in (k, k + 1):
                if (3**kk) << j > (1 << n): nxt[kk] = nxt.get(kk, 0) + c
        cur = nxt; out.append(sum(cur.values()))
    return out
ex = descent_exact(8, 400)
print('part 2  descent definition, threshold 2^-8, exact integer counts (compare n-4bab03d960: 0.89 0.53 0.136 8.9e-3 1.9e-7):')
print('   d=16: %.3f  d=32: %.3f  d=64: %.4f  d=128: %.2e  d=400: %.2e' % tuple(ex[d - 1] / 2**d for d in (16, 32, 64, 128, 400)))
def descent_float(j, dmax, marks=(), wfac=8, wmin=300):
    """same DP in floats.  Weights decay like 0.585^i away from the barrier, but the far states carry the future
    (their survival chance grows at the inverse rate), so the window must be several sqrt(n) wide: wfac*sqrt(n)+wmin states.
    returns {d: ln share(d)}"""
    kmin = 0; w = [1.0]; lg = 0.0; out = {}; pw = 1 << j; two = 1; p3 = 1   # alive iff 3^k * 2^j > 2^n ; p3 = 3^kmin
    for n in range(1, dmax + 1):
        two <<= 1
        nk = kmin
        while p3 * pw <= two: p3 *= 3; nk += 1
        off = nk - kmin
        A = w + [0.0]; B = [0.0] + w                       # A[i] = w(k), B[i] = w(k-1), k = kmin + i
        w = [(a + b) * 0.5 for a, b in zip(A[off:], B[off:])]
        kmin = nk
        width = int(wfac * sqrt(n)) + wmin
        if len(w) > width: del w[width:]
        if n % 40 == 0 or n in marks:
            s = sum(w); lg += log(s); w = [x / s for x in w]
            if n in marks: out[n] = lg
    return out
marks = sorted(set([16, 32, 64, 128, 400] + [DMAX >> i for i in range(0, 8)]))
fl = descent_float(8, DMAX, marks=marks)
print('   float DP vs exact at d=400: %.9e vs %.9e' % (exp(fl[400]), ex[399] / 2**400))
print('   rate from  rho = (2^1.5 * share(2d)/share(d))^(1/d)   [model share ~ C rho^d d^-3/2]  and without the d^-3/2 correction:')
for i in range(6, -1, -1):
    d = DMAX >> (i + 1); d2 = DMAX >> i
    if d in fl and d2 in fl and d2 == 2 * d:
        r0 = exp((fl[d2] - fl[d]) / d); r1 = exp((fl[d2] - fl[d] + 1.5 * log(2)) / d)
        print('   d=%7d..%7d  uncorrected %.8f   corrected %.8f   (Lagarias %.8f, cos15 %.8f)' % (d, d2, r0, r1, M(s_star), M(0.5)))
# ---------- part 3
print('part 3  pure-descent ratios N(d+1)/N(d) at the V J thresholds (one arm each), against R_(d+1)/R_d of n-80d9ed8bb8')
for j, nm in ((log2(324), '1/324'), (log2(2916), '1/2916')):
    cur = {0: 1}; cnt = []
    thr = 324 if nm == '1/324' else 2916
    for n in range(1, 60):
        nxt = {}
        for k, c in cur.items():
            for kk in (k, k + 1):
                if thr * 3**kk > (1 << n): nxt[kk] = nxt.get(kk, 0) + c
        cur = nxt; cnt.append(sum(cur.values()))
    print('   threshold %s: ratios at d=12..19: %s ; at d=30,40,50: %s' % (nm, ' '.join('%.3f' % (cnt[d] / cnt[d - 1]) for d in range(12, 20)), ' '.join('%.3f' % (cnt[d] / cnt[d - 1]) for d in (30, 40, 50))))
print('   observed (exact levels): row (2,1) 1.987 1.984 1.980 1.972 1.964 (d=12..17); row (2,2) 1.911 1.890 1.865 (d=12..15)')
print('   asymptotic forms at d=12..17: geometric*d^-3/2: %s ; d^-1/2: %s' % (' '.join('%.3f' % (2 * M(s_star) * (1 - 1.5 / d)) for d in range(12, 18)), ' '.join('%.3f' % (2 * (1 - 0.5 / d)) for d in range(12, 18))))
# ---------- part 4
def step(e, D, p):
    if D % 2 == 0:
        if p == 0: return e, D // 2
        return (e, (3 * D + 1 - 3**e) // 2) if e >= 0 else (e, (3 * D + 3**(-e) - 1) // 2)
    if p == 0: return (e + 1, (3 * D + 1) // 2) if e >= 0 else (e + 1, (D + 3**(-e - 1)) // 2)
    return (e - 1, (D - 3**(e - 1)) // 2) if e >= 1 else (e - 1, (3 * D - 1) // 2)
def dp(e0, D0, depth):
    cur = {(e0, D0): 1}; surv = []
    for d in range(1, depth + 1):
        nxt = {}
        for (e, D), w in cur.items():
            for p in (0, 1):
                s = step(e, D, p)
                if s != (0, 0): nxt[s] = nxt.get(s, 0) + w
        cur = nxt; surv.append(F(sum(cur.values()), 2**d))
    return surv
print('part 4  merge definition: share of 2-adic classes whose pair chain is NOT absorbed at (0,0) by step h')
for name, e0, D0 in (('4244 (3,-34)', 3, -34), ('4575 (6,-1747)', 6, -1747)):
    sv = dp(e0, D0, 22)
    print('   %s exact DP: survival at h=22 = %s = %.6f  (merged %.4f%%; Dingus81/ryansandford: 117389 resp. 3031 of 2^22)' % (name, sv[21], float(sv[21]), 100 * (1 - float(sv[21]))))
    rnd = random.Random(20261215 + e0)
    hs = [2**i for i in range(4, HL + 1)]; alive = dict.fromkeys(hs, 0); H = hs[-1]
    for _ in range(NS):
        e, D = e0, D0; h = 0; nxt_i = 0
        bits = 0; nb = 0
        while True:
            if nb == 0: bits = rnd.getrandbits(60); nb = 60
            pbit = bits & 1; bits >>= 1; nb -= 1
            e, D = step(e, D, pbit); h += 1
            if e == 0 and D == 0: break
            if h == hs[nxt_i]:
                alive[h] += 1; nxt_i += 1
                if nxt_i == len(hs): break
    prev = None
    print('   %s Monte Carlo, %d seeded samples: h, survival S(h) (+-1 sigma), S*sqrt(h), local slope d ln S / d ln h, S(2h)/S(h)' % (name, NS))
    for h in hs:
        S = alive[h] / NS; se = sqrt(S * (1 - S) / NS)
        extra = ''
        if prev: extra = '  slope %+.3f   ratio %.3f' % (log(S / prev) / log(2), S / prev)
        print('      h=%6d  S=%.4f +-%.4f   S*sqrt(h)=%.3f%s' % (h, S, se, S * sqrt(h), extra))
        prev = S
    print('      a geometric law would give ratio S(2h)/S(h) -> 0 ; h^(-1/2) gives slope -0.5, ratio 0.707')
