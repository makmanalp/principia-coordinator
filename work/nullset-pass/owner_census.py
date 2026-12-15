#!/usr/bin/env python3
"""Owner-line census for backlog #179 pass 3 (Dingus87). Stdlib, exact integers. Nothing here is Lean-checked.
For each integer t in [LO,HI) on the owner line S(t) = S0 + S1*t of issuer 4244 or 4575 (arms S and 9S-1 under
the shortcut map T), record
  A  the (e,D) pair chain is absorbed at (0,0): equal-clock merge on a whole 2-adic cylinder of t
  B  Merged at this t only: T^k S = T^k(9S-1) for some k, chain never absorbed before both arms sit in {1,2}
  C  not Merged: both arms reach 1 and the total stopping times have opposite parity (they meet at unequal clocks)
and check, independently of the chain, the parity criterion  Merged(S) <=> sigma(S) = sigma(9S-1) mod 2
(sigma = number of T-steps to first reach 1).  Also: residue breakdown of class C (does the line dodge the coin?),
first clock at which each arm is below S, and the first unequal-clock meeting (smallest i+j) for the first few C.
Usage: owner_census.py ISSUER LO HI"""
import sys
ISS = {  # issuer: (S0, S1, source clock, e0, D0)   (from n-be96846afa, n-1a7f123b55; re-derived in check_forms)
 4244: (833545882162, 1174136684544, 29, 3, -34),
 4575: (18796399847218, 37572373905408, 34, 6, -1747)}
def T(n): return n >> 1 if n & 1 == 0 else (3 * n + 1) >> 1
def step(e, D, p):
    # state: 3^max(-e,0) Y - 3^max(e,0) X = D at equal clock; p = X mod 2
    if D % 2 == 0:
        if p == 0: return e, D // 2
        return (e, (3 * D + 1 - 3**e) // 2) if e >= 0 else (e, (3 * D + 3**(-e) - 1) // 2)
    if p == 0: return (e + 1, (3 * D + 1) // 2) if e >= 0 else (e + 1, (D + 3**(-e - 1)) // 2)
    return (e - 1, (D - 3**(e - 1)) // 2) if e >= 1 else (e - 1, (3 * D - 1) // 2)
def check_forms(iss):
    S0, S1, c, e0, D0 = ISS[iss]
    a, b = S0, S1; a2, b2 = 9 * S0 - 1, 9 * S1
    for _ in range(c):
        assert b % 2 == 0 and b2 % 2 == 0
        a, b = (a // 2, b // 2) if a % 2 == 0 else ((3 * a + 1) // 2, 3 * b // 2)
        a2, b2 = (a2 // 2, b2 // 2) if a2 % 2 == 0 else ((3 * a2 + 1) // 2, 3 * b2 // 2)
    assert b % 2 == 1 and b2 == 3**e0 * b and a2 == 3**e0 * a + D0
    return a, b
def sigma(n):
    k = 0
    while n != 1: n = T(n); k += 1
    return k
def classify(iss, t):
    S0, S1, c, e0, D0 = ISS[iss]
    S = S0 + S1 * t; x = S; y = 9 * S - 1
    dx = dy = None
    for k in range(c):
        x, y = T(x), T(y)
        if dx is None and x < S: dx = k + 1
        if dy is None and y < S: dy = k + 1
    e, D = e0, D0; k = c; cls = None; kk = None
    while not (x <= 2 and y <= 2):
        assert 3**max(-e, 0) * y - 3**max(e, 0) * x == D
        if cls is None:
            if (e, D) == (0, 0): cls, kk = 'A', k
        if x == y and cls is None: cls, kk = 'B', k
        e, D = step(e, D, x & 1); x, y = T(x), T(y); k += 1
        if dx is None and x < S: dx = k
        if dy is None and y < S: dy = k
    if cls is None:
        if x == y: cls, kk = 'B', k
        else: cls, kk = 'C', k
    return cls, kk, dx, dy
def first_unequal_meeting(S):
    xs = {}; x = S; i = 0
    while x != 1: xs.setdefault(x, i); x = T(x); i += 1
    xs.setdefault(1, i)
    y = 9 * S - 1; j = 0
    while y not in xs: y = T(y); j += 1
    return y, xs[y], j
if __name__ == '__main__':
    iss, lo, hi = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    a, b = check_forms(iss); S0, S1, c, e0, D0 = ISS[iss]
    print('issuer %d: S(t) = %d + %d t;  T^%d S = %d + %d t;  T^%d(9S-1) = 3^%d X %+d   (forms ok)' % (iss, S0, S1, c, a, b, c, e0, D0))
    cnt = {'A': 0, 'B': 0, 'C': 0}; firstC = []; par_bad = 0
    byres = {}  # (modulus, residue) -> [n, C]
    MODS = (2, 4, 8, 16, 32, 64, 3, 9, 27, 5, 7)
    dec = [[0, 0, 0, 0] for _ in range(10)]; maxk = {'A': 0, 'B': 0, 'C': 0}
    nodesc = 0; desc_first = {'x': 0, 'y': 0, 'tie': 0}
    for t in range(lo, hi):
        S = S0 + S1 * t
        cls, k, dx, dy = classify(iss, t)
        par = (sigma(S) - sigma(9 * S - 1)) % 2
        if (cls == 'C') != (par == 1): par_bad += 1
        cnt[cls] += 1; maxk[cls] = max(maxk[cls], k)
        if cls == 'C' and len(firstC) < 12: firstC.append(t)
        for m in MODS:
            v = byres.setdefault((m, t % m), [0, 0]); v[0] += 1; v[1] += (cls == 'C')
        d = dec[(t - lo) * 10 // (hi - lo)]; d[0] += 1; d['ABC'.index(cls) + 1] += 1
        if dx is None or dy is None: nodesc += 1
    n = hi - lo
    print('t in [%d,%d): n=%d  A %d (%.4f)  B %d (%.4f)  C %d (%.4f);  C/(B+C) = %.4f' % (lo, hi, n, cnt['A'], cnt['A']/n, cnt['B'], cnt['B']/n, cnt['C'], cnt['C']/n, cnt['C']/max(1, cnt['B']+cnt['C'])))
    print('parity criterion (class C <=> sigma(S), sigma(9S-1) of opposite parity): mismatches = %d of %d' % (par_bad, n))
    print('first C: %s;  largest clock seen per class: %s;  owners where an arm never goes below S before {1,2}: %d' % (firstC, maxk, nodesc))
    print('by decile of t (n, A, B, C share):')
    for i, d in enumerate(dec): print('   decile %d: n=%d A %.3f B %.3f C %.3f' % (i, d[0], d[1]/d[0], d[2]/d[0], d[3]/d[0]))
    p = cnt['C'] / n
    print('class C share by residue of t (z = deviation from overall share in binomial sigmas):')
    worst = 0
    for m in MODS:
        row = []
        for r in range(m):
            nn, cc = byres.get((m, r), [0, 0])
            z = (cc - nn * p) / (nn * p * (1 - p))**0.5 if nn else 0; worst = max(worst, abs(z))
            if m <= 9: row.append('%d:%.3f(z%+.1f)' % (r, cc / nn if nn else 0, z))
        if m <= 9: print('   mod %d: %s' % (m, ' '.join(row)))
    lo_share = min((cc / nn) for (m, r), (nn, cc) in byres.items() if nn)
    hi_share = max((cc / nn) for (m, r), (nn, cc) in byres.items() if nn)
    print('   over all %d residue classes tested (mod %s): C share between %.3f and %.3f, max |z| = %.2f; classes with C share 0: %d' % (len(byres), ','.join(map(str, MODS)), lo_share, hi_share, worst, sum(1 for v in byres.values() if v[1] == 0)))
    print('first unequal-clock meetings for the first C owners (t: value, clock on S, clock on 9S-1):')
    for t in firstC[:6]:
        S = S0 + S1 * t; v, i, j = first_unequal_meeting(S); print('   t=%d: meet at %d, clocks %d / %d (difference %d, odd)' % (t, v, i, j, j - i))
