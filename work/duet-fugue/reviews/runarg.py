"""Control of acedc341 inequalities on actual 3x+d cycles (own stdlib script). For 3x+d: Z_{i+1}/Z_i = lam*(1+d/(3x_i)), h = 1+d/(3m)."""
import math, random
from math import gcd
random.seed(7)
def cycles(dmax=200, xmax=3000):
    out = []; seen = set()
    for d in range(1, dmax + 1, 2):
        if d % 3 == 0: continue
        for x0 in range(1, xmax, 2):
            if gcd(x0, d) != 1: continue
            x = x0; orbit = []
            for _ in range(3000):
                y = 3 * x + d; e = (y & -y).bit_length() - 1; orbit.append((x, e)); x = y >> e
                if x > 10 ** 12: break
                if x == x0: break
            if x != x0: continue
            key = (d, min(o[0] for o in orbit))
            if key in seen: continue
            seen.add(key)
            i0 = min(range(len(orbit)), key=lambda i: orbit[i][0])
            orbit = orbit[i0:] + orbit[:i0]
            out.append((d, orbit))
    return out
cyc = [c for c in cycles() if len(c[1]) >= 3]
viol = 0; tests = 0
for d, orb in cyc:
    K = len(orb); S = sum(e for _, e in orb); sig = S / K; Lam = S * math.log(2) - K * math.log(3)
    if Lam <= 0: continue
    lam = math.exp(-Lam / K); m = min(x for x, _ in orb)
    A = [0]
    for _, e in orb: A.append(A[-1] + e)
    Z = [2 ** (A[i] - i * sig) * orb[i][0] for i in range(K)]
    for _ in range(60):
        def lift():
            t = random.randrange(K); dd = random.randrange(-3, 4)
            c = 2 ** (dd - A[t] + t * sig)
            return t, c
        Pl = [lift() for _ in range(random.choice((1, 2)))]; Ql = [lift() for _ in range(random.choice((1, 2)))]
        P = [sum(c * Z[(i + t) % K] for t, c in Pl) for i in range(K)]
        Qv = [sum(c * Z[(i + t) % K] for t, c in Ql) for i in range(K)]
        Asum = sum(c for _, c in Pl); Bsum = sum(c for _, c in Ql)
        r = [abs(math.log(P[i] / Qv[i])) for i in range(K)]
        tau = random.choice([0.0, sorted(r)[random.randrange(K)]])
        acc = [ri <= tau + 1e-15 for ri in r]
        if not any(acc): continue
        tests += 1
        # runs of rejected (cyclic)
        k0 = acc.index(True); seq = acc[k0:] + acc[:k0]
        runs = []; cur = 0
        for a in seq:
            if a:
                if cur: runs.append(cur); cur = 0
            else: cur += 1
        if cur: runs.append(cur)
        e = sum(runs); R = max(runs, default=0)
        gam = max(abs(math.log(Asum / Bsum)) - tau, 0)
        b1 = gam <= R * Lam / K + 1e-12
        rhs = (1 - lam) / (3 * m * (1 - lam ** K)) * sum(((l + 1) ** 2) // 4 for l in runs) * d
        b2 = 1 - math.exp(-gam) <= rhs + 1e-12
        b3 = rhs <= (1 - lam) * (e + 1) ** 2 * d / (12 * m * (1 - lam ** K)) + 1e-12
        if not (b1 and b2 and b3): viol += 1
print('cycles used', len(cyc), 'tests', tests, 'violations', viol)
