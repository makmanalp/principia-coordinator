#!/usr/bin/env python3
"""Pump finder on the H1 pair walk (Dingus41, backlog #82).  Exact integers, stdlib only.
Usage: python3 -I finder.py L X       (L = free bits of the certificate budget, X = extra depth)
Enumerates every parity path of L free bits below B = 18 mod 64 (pair state (2,-28) after the 6 forced bits) and collects
 - merge exits : first arrival at state (0,0)                       (T^n B = T^n(9B-1))
 - relay exits : first arrival at (2,-1) with x' = 1 mod 9  (orient 0: c = T^n B,      T^n(9B-1) = 9c-1)
                 or at (-2,-1) with y' = 1 mod 9            (orient 1: c = T^n(9B-1),  T^n B     = 9c-1)
For each exit path and each canonical loop on it (state_i = state_j first return, shortest prefix) a family (p, w, e).
Writes families_L<L>.tsv and the union mass of the pumped cells p w^m e, m >= 2, at clocks beyond the budget."""
import sys, os, collections, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction
from walk import step, run, cell, centre, cycle_point, H1_FORCED, H1_START

L = int(sys.argv[1]); X = int(sys.argv[2])
RHO = 10224495779
def row_of_res(B):                     # k of row (2,k) from B mod 2^40
    u = ((B - 82) // 64 * pow(9, -1, 1 << 40)) % (1 << 40)
    d = (u - RHO) % (1 << 40); k = 1
    while d % 2 == 0 and k < 30: d //= 2; k += 1
    return k
S0 = run(H1_START, H1_FORCED); assert S0 == (2, -28)
A0, INV2 = 26, 41                      # T^6(18 + 64 t) = 26 + 81 t ;  1/2 mod 81
def m81_of(word):                      # T^n(B) mod 81 on the cell (4 odd steps already in the forced prefix)
    a = A0
    for b in word: a = (a * INV2) % 81 if b == 0 else ((3 * a + 1) * INV2) % 81
    return a
def relay_ok(word, orient):
    a = m81_of(word)
    return a % 9 == 1 if orient == 0 else a == 8
fam = []; exits = collections.Counter()
states = [S0] * (L + 1); bits = [0] * L; m81 = [A0] * (L + 1); relay_seen = [False] * (L + 1)
def record(kind, n, orient=0):
    exits[(kind, n)] += 1
    for i in range(n):
        si = states[i]
        for j in range(i + 1, n):
            if states[j] == si:
                if not (i >= 1 and bits[i - 1] == bits[j - 1] and states[i - 1] == states[j - 1]):
                    w = tuple(bits[i:j]); e = tuple(bits[j:n])
                    if e[:len(w)] != w: fam.append((kind, tuple(bits[:i]), w, e, si, orient))
                break                  # first return only
def dfs(n):
    st = states[n]
    if st == (0, 0): record('merge', n); return
    rs = relay_seen[n]
    if n > 0 and not rs:
        if st == (2, -1) and m81[n] % 9 == 1: record('relay', n, 0); rs = True
        elif st == (-2, -1) and m81[n] == 8: record('relay', n, 1); rs = True
    if n == L: return
    for b in (0, 1):
        bits[n] = b; states[n + 1] = step(st, b); relay_seen[n + 1] = rs
        a = m81[n]; m81[n + 1] = (a * INV2) % 81 if b == 0 else ((3 * a + 1) * INV2) % 81
        dfs(n + 1)
dfs(0)
print('budget L = %d free bits (clock %d), extra depth X = %d' % (L, L + 6, X))
for kind in ('merge', 'relay'):
    tot = sum(Fraction(c, 1 << n) for (k, n), c in exits.items() if k == kind)
    print(' %s exit cells with clock <= %d: %d, mass %.6f of H1' % (kind, L + 6, sum(c for (k, n), c in exits.items() if k == kind), tot))
fam = sorted(set(fam), key=lambda f: (f[0], len(f[1]) + len(f[2]) + len(f[3]), f[1], f[2], f[3]))
print(' canonical families (p,w,e), |p|+|w|+|e| <= L: %d merge, %d relay' % (sum(f[0] == 'merge' for f in fam), sum(f[0] == 'relay' for f in fam)))
print(' distinct loops (p,w): %d ; distinct centres: %d' % (len({(f[1], f[2]) for f in fam}), len({centre(H1_FORCED + f[1], f[2]) for f in fam})))
out = {}
for kind in ('merge', 'relay'):
    cells = set(); allm = 0; somem = 0
    for f in fam:
        if f[0] != kind: continue
        _, p, w, e, st, orient = f
        z = p + w + w + e; ok_all = True
        while len(z) <= L + X:
            ok = kind == 'merge' or relay_ok(z, orient)
            ok_all &= ok
            if ok and len(z) > L: cells.add(z)
            z = z[:len(p)] + w + z[len(p):]
        allm += ok_all; somem += 1
    by = collections.Counter(len(z) for z in cells)
    tot = sum(Fraction(by[n], 1 << n) for n in by)
    print(' %s: union of pumped cells (m >= 2) at clocks %d..%d: %d cells, mass %.6e of H1%s' % (kind, L + 7, L + X + 6, len(cells), tot,
          '' if kind == 'merge' else '   (%d of %d relay families keep the 3-adic gate for every m tested)' % (allm, somem)))
    out[kind] = dict(by)
pickle.dump((L, X, dict(exits), out), open('pumped_L%d.pkl' % L, 'wb'))
def s(t): return ''.join(map(str, t)) or '-'
stat = collections.Counter()
with open('families_L%d.tsv' % L, 'w') as fo:
    fo.write('# kind\trow(2,k)\tprefix\tloop\texit\tstate_k\tstate_c\torient\tclock(m=1)\tperiod\todd_w\tloop_type\todd_total(m=1)\tcentre_B*\tgate_at_centre\n')
    for kind, p, w, e, st, orient in fam:
        Bc = centre(H1_FORCED + p, w)
        r, a, o = cell(H1_FORCED + p + w + e)
        k = row_of_res(r)
        lt = 'contracting' if 3 ** sum(w) < 2 ** len(w) else 'expanding'
        gate = '-'
        if kind == 'relay':
            # image of the cycle point under the exit word, as a 3-adic residue mod 81
            xc = cycle_point(w); r2, a2, o2 = cell(w + e)
            # exit branch applied to x*: x' = a_e + 3^o_e (x* - r_e)/2^|e| on the cylinder of e ; use w+e so that the residue is right
            xe = a2 + Fraction(3 ** o2, 1 << len(w + e)) * (xc - r2)
            v = xe.numerator * pow(xe.denominator, -1, 81) % 81
            good = (v % 9 == 1) if orient == 0 else (v == 8)
            gate = 'yes' if good else 'no'
        stat[(kind, lt, gate, 'k<=4' if k <= 4 else 'k>4')] += 1
        fo.write('%s\t%d\t%s\t%s\t%s\t%d\t%d\t%d\t%d\t%d\t%d\t%s\t%d\t%s\t%s\n' % (kind, k, s(p), s(w), s(e), st[0], st[1], orient,
                 6 + len(p) + len(w) + len(e), len(w), sum(w), lt, o, Bc, gate))
for key in sorted(stat): print('  ', key, stat[key])
print(' wrote families_L%d.tsv' % L)
