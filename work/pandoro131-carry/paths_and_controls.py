"""Independent actual-integer replay of the readout (pp. 7-9) and world controls. Stdlib, python3 -I.
Part 1: build 4+4 integer paths of the shortcut map in one band with equal ordinary sums, digits designed through
an integral carry run; recompute q_t from the integers (definition p. 7), check |q|<=144 at markers, Z'-difference
= 2 q_M, and q_t = 9 a_t at every read date when q_M = 0.  Part 2: cycles of 3x-1, 3x+5 and bounded-ratio integer
cycles in worlds d = 2^n - 3^k."""
import random
from fractions import Fraction as Fr
from math import log
random.seed(131)
p, b = Fr(665, 1054), Fr(4, 5)
al = 1 - p; be = 3 * al - 1; c = 1 - 2 * al; dd = c - 2 * be
W = (al + Fr(3814049, 10**7)) / 2; e = W - al
Ilo, Ihi = be + e + (dd - e) / 5, be + dd - (dd - e) / 5        # read interval I inside (beta+e, beta+d)
Mmax = 190
r = [(b - p * t) % 1 for t in range(Mmax + 2)]
n = [0]
for t in range(Mmax + 1): n.append(n[-1] + (1 if r[t] < p else 0))
var = [t >= 1 and r[t] <= W for t in range(Mmax + 1)]
marker = [be <= r[t] < 2 * be for t in range(Mmax + 1)]

def design(target_zero):
    """random digits d[j][t] (j<4 side A, j>=4 side B), parity-feasible, carry run integral; return digits, q, a"""
    while True:
        d = [[0] * (Mmax + 1) for _ in range(8)]; q = {1: Fr(0)}; ok = True
        for t in range(1, Mmax):
            if var[t]:
                cands = []
                for bits in range(256):
                    col = [(bits >> j) & 1 for j in range(8)]
                    # extra site (r>=alpha) digit <= previous base digit (parity in {0,1})
                    if r[t] >= al and any(col[j] > d[j][t - 1] for j in range(8)): continue
                    a = sum(col[:4]) - sum(col[4:])
                    qn = 3 ** (n[t + 1] - n[t]) * (q[t] - a) / 2
                    # look ahead two zero-digit steps when not variable
                    qq, s, good = qn, t + 1, True
                    while s <= Mmax - 1 and not var[s]:
                        qq = 3 ** (n[s + 1] - n[s]) * qq / 2; s += 1
                        if qq.denominator != 1: good = False; break
                    if good and qn.denominator == 1 and (qn != 0 or random.random() < .5): cands.append(col)
                if not cands: ok = False; break
                col = random.choice(cands)
                for j in range(8): d[j][t] = col[j]
            a = sum(d[j][t] for j in range(4)) - sum(d[j][t] for j in range(4, 8))
            q[t + 1] = 3 ** (n[t + 1] - n[t]) * (q[t] - a) / 2
            if q[t + 1].denominator != 1: ok = False; break
        if not ok: continue
        def nzreads(M):
            return sum(1 for t in range(1, M - 10) if marker[t] and Ilo <= r[t] <= Ihi and
                       sum(d[j][t] for j in range(4)) != sum(d[j][t] for j in range(4, 8)))
        ms = [t for t in range(2, Mmax) if marker[t] and (q[t] == 0) == target_zero and t > 120 and nzreads(t) >= 2]
        if ms: return d, q, ms[-1]

def lift(H, M):
    """least x >= 0 mod 2^(M-1) with 2x+1 == -sum_{s=1}^M 2^(s-1) 3^(-H_s) (mod 2^M)"""
    mod = 2 ** M; inv3 = pow(3, -1, mod)
    s = sum(2 ** (s - 1) * pow(inv3, H[s], mod) for s in range(1, M + 1)) % mod
    return ((-s - 1) % mod) // 2 % 2 ** (M - 1)

def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2

def build(target_zero):
    d, q, M = design(target_zero)
    H = [[n[t] + d[j][t] for t in range(Mmax + 1)] for j in range(8)]
    X = 2 ** (Mmax + 24); m = 2 ** (Mmax - 1)
    xs = []
    for j in range(8):
        res = lift(H[j], Mmax)
        target = int(X * 3 ** float(b - Fr(1, 400)))          # start height just under b
        xs.append(res + (target - res) // m * m + random.randrange(-50, 50) * m)
    diff = sum(xs[:4]) - sum(xs[4:])
    assert diff % m == 0, "sums not congruent"
    xs[7] += diff
    assert sum(xs[:4]) == sum(xs[4:])
    paths = []
    for j in range(8):
        x, row = xs[j], [xs[j]]
        for t in range(Mmax - 1): x = T(x); row.append(x)
        paths.append(row)
        Hact = [0]
        for t in range(Mmax - 1): Hact.append(Hact[-1] + row[t] % 2)
        assert Hact == H[j][:Mmax], "parity word not realized"
    lo = min(min(rw[:M + 1]) for rw in paths); hi = max(max(rw[:M + 1]) for rw in paths)
    qa = {}
    for t in range(1, M + 1):        # q_t from the integers, definition p. 7
        num = sum((1 if j < 4 else -1) * 3 ** (n[t] + 1 - H[j][t - 1]) * (2 * paths[j][t - 1] + 1) for j in range(8))
        assert num % 2 == 0 and num // 2 == q[t]
        qa[t] = num // 2
    Zp = [sum(3 ** (n[M] + 1 - H[j][M - 1]) * (2 * paths[j][M - 1] + 1) for j in rng) for rng in (range(4), range(4, 8))]
    a = {t: sum(d[j][t] for j in range(4)) - sum(d[j][t] for j in range(4, 8)) for t in range(Mmax)}
    mk = [t for t in range(1, M + 1) if marker[t]]
    reads = [t for t in mk if Ilo <= r[t] <= Ihi and t + 11 <= M]
    return dict(x_bits=max(x.bit_length() for x in xs), ratio=hi / lo, M=M, steps=8 * M,
                maxq_marker=max(abs(qa[t]) for t in mk), Zdiff_over2=(Zp[0] - Zp[1]) // 2, qM=qa[M],
                nonzero_a=sum(1 for t in range(1, M) if a[t]), markers=len(mk), reads=len(reads),
                readout_ok=all(qa[t] == 9 * a[t] for t in reads) if qa[M] == 0 else None,
                nonzero_reads=sum(1 for t in reads if a[t]), carries9=sum(1 for t in mk if abs(qa[t]) == 9))

print("Part 1 (Computed). W=%.5f, I=[%.5f,%.5f] in phase" % (float(W), float(Ilo), float(Ihi)))
for tz in (True, True, True, False):
    print("  ", build(tz))

import sys
if 'part1' in sys.argv: sys.exit()
# ---------------- Part 2: controls ----------------
def Td(x, d): return x // 2 if x % 2 == 0 else (3 * x + d) // 2
def cycles(d, lim):
    seen, out = set(), []
    for x0 in range(1, lim):
        if x0 in seen: continue
        path, x = [], x0
        pos = {}
        while x not in pos and x not in seen and x < 10**8:
            pos[x] = len(path); path.append(x); x = Td(x, d)
        if x in pos:
            cyc = path[pos[x]:]; out.append((min(cyc), len(cyc), max(cyc) / min(cyc)))
        seen.update(path)
    return out
for d in (-1, 5):
    print("Part 2 world 3x%+d cycles (min, period, max/min):" % d, [(m, L, round(rt, 3)) for m, L, rt in cycles(d, 3000)])

g = log(2) / log(3)
def band_cycles(nn, k, R=4.5):
    """integer cycles of T_d, d = 2^n - 3^k, from parity words with k ones whose max/min <= R (DFS on heights)"""
    d = 2 ** nn - 3 ** k; w = log(R, 3) + .02; found = set()
    def rec(word, h, lo, hi, ones):
        t = len(word)
        if ones > k or ones + (nn - t) < k or hi - lo > w: return
        if t == nn:
            # cycle point x = S where T^n x = (3^k x + d S)/2^n
            x = 0; o = 0
            for i, bit in enumerate(word):
                if bit: o += 1
            S, ok = 0, 0
            for i, bit in enumerate(word):
                if bit: ok += 1; S += 3 ** (k - ok) * 2 ** i
            x = S; orbit = []
            for i in range(nn):
                if x % 2 != word[i]: return
                orbit.append(x); x = Td(x, d)
            if x != S: return
            if max(orbit) <= R * min(orbit): found.add(min(orbit))
            return
        for bit in (0, 1):
            h2 = h + bit - g
            rec(word + [bit], h2, min(lo, h2), max(hi, h2), ones + bit)
    rec([1], 1 - g, 0, 1 - g, 1)
    return d, sorted(found)
for nn, k in ((19, 12), (27, 17), (38, 24), (46, 29)):
    d, mins = band_cycles(nn, k)
    X = min(mins)
    print("Part 2 world d=2^%d-3^%d=%d: %d integer cycles with max/min<=4.5; mins in [%.3g,%.3g]; |d|/X=%.3g; "
          "cycles ~ X^%.3f; period n=%d vs X^.195=%.0f; |d| n^5.12 / X = %.3g"
          % (nn, k, d, len(mins), X, max(mins), abs(d) / X, log(len(mins)) / log(max(mins)), nn, X ** .195, abs(d) * nn ** 5.12 / X))
