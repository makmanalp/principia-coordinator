"""Coda: control test of alfredrossi cfdc64d6 (strict cycle descent from a reflected window) on 3x+d cycles.
For each cycle (odd sites x_i, halvings e_i, t_i cumulative, period K, total S) and lags 1<=U<V<=2K:
A = max D_U, B = min D_V (forced by R_i L_i = 0 with R, L >= 0 and each positive somewhere), require
D_U(i)=A or D_V(i)=B for all i, both D_U and D_V non-constant, w_i = t_{i+V} - R_i strictly increasing.
Then 2^{w_i} x'_i = 2^{t_{i+V}} x_{i+V} + 2^{B-A} 2^{t_{i+U}} x_{i+U} - 2^B 2^{t_i} x_i (exact).
Check: x' positive odd integers, 2^{w_{i+1}-w_i} x'_{i+1} = 3 x'_i + d, min x' < min x, max x' > max x."""
from fractions import Fraction as F
from math import gcd
def oddstep(x, d):
    z = 3 * x + d; e = 0
    while z % 2 == 0: z //= 2; e += 1
    return z, e
def cycles(d, xmax):
    seen, out = set(), []
    for x0 in range(1, xmax, 2):
        if x0 in seen: continue
        path, pos, x = [], {}, x0
        while x not in pos and x not in seen and x < 10 ** 12:
            pos[x] = len(path); path.append(x); x, _ = oddstep(x, d)
        if x in pos:
            cyc = path[pos[x]:]
            m = min(cyc); i = cyc.index(m); cyc = cyc[i:] + cyc[:i]
            out.append(cyc)
        seen.update(path)
    return out
stats = dict(cycles=0, windows=0, ok=0, bad=0)
examples = []
for d in range(1, 200, 2):
    if d % 3 == 0: continue
    for cyc in cycles(d, 20001):
        K = len(cyc)
        if K < 2: continue
        if gcd(d, gcd(*cyc)) != 1: continue          # primitive cycles only
        stats['cycles'] += 1
        es = [oddstep(x, d)[1] for x in cyc]; S = sum(es)
        t = [0]
        for j in range(3 * K + 2): t.append(t[-1] + es[j % K])
        X = lambda i: cyc[i % K]
        T = lambda i: t[i % K] + (i // K) * S if i >= 0 else None
        for V in range(2, 2 * K + 1):
            for U in range(1, V):
                DU = [T(i + U) - T(i) for i in range(K)]; DV = [T(i + V) - T(i) for i in range(K)]
                if len(set(DU)) == 1 or len(set(DV)) == 1: continue
                A, B = max(DU), min(DV)
                if not all(DU[i] == A or DV[i] == B for i in range(K)): continue
                R = [A - DU[i] for i in range(K)]
                w = [T(i + V) - R[i % K] for i in range(K + 1)]
                w[K] = w[0] + S
                if not all(w[i] < w[i + 1] for i in range(K)): continue
                stats['windows'] += 1
                xp = []
                for i in range(K):
                    val = (F(2) ** T(i + V) * X(i + V) + F(2) ** (B - A + T(i + U)) * X(i + U) - F(2) ** (B + T(i)) * X(i)) / F(2) ** w[i]
                    xp.append(val)
                good = all(v.denominator == 1 and v > 0 and v.numerator % 2 == 1 for v in xp)
                if good:
                    gaps = [w[i + 1] - w[i] for i in range(K)]
                    good = all(2 ** gaps[i] * xp[(i + 1) % K] == 3 * xp[i] + d for i in range(K))
                    good = good and min(xp) < min(cyc) and max(xp) > max(cyc)
                if good:
                    stats['ok'] += 1
                    if len(examples) < 4: examples.append((d, K, S, cyc[:4], (U, V, A, B), [int(v) for v in xp][:4], min(cyc), int(min(xp))))
                else:
                    stats['bad'] += 1
                    if stats['bad'] <= 5: print('FAIL', d, K, S, cyc, (U, V, A, B), xp)
print(stats)
for ex in examples: print('example d=%d K=%d S=%d cyc~%s window(U,V,A,B)=%s new~%s min %d -> %d' % ex)
