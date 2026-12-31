"""Referee replay for n-e8bbe4d46f (R1-R4): own stdlib code, exact integers for c_n, floats for constants."""
import math
from fractions import Fraction as Fr
b = [0.704324, 0.552418, 0.447582, 0.109072, 0.038934, 0.054368]
Q = [[-3, 1], [-2, 1], [-4, 1], [-12, 5], [144, -102, 17], [144, -108, 19]]   # coeffs low->high
deg = [len(q)-1 for q in Q]
print('identities: degree', round(sum(d*x for d, x in zip(deg, b)), 9), '| 3-adic', round(b[0]+b[3]+2*b[4]+2*b[5], 9), '| 2-adic', round(b[1]+2*b[2]+2*b[3]+3*b[4]+4*b[5], 9))
def v(p, x):
    if x == 0: return 10**9
    k = 0
    while x % p == 0: x //= p; k += 1
    return k
w3 = [min(v(3, c) + j for j, c in enumerate(q)) for q in Q]
w2 = [min(v(2, c) + 2*j for j, c in enumerate(q)) for q in Q]
print('Gauss weights w3', w3, 'w2', w2, '(report lists w2 = (1,2,0,2,3,4))')
def pev(q, x): return sum(c*x**j for j, c in enumerate(q))
def logF(x):
    vals = [abs(pev(q, x)) for q in Q]
    if min(vals) == 0: return -math.inf
    return sum(bi*math.log(t) for bi, t in zip(b, vals)) - math.log(x)
def logG(r): return sum(bi*math.log(abs(pev(q, -r))) for bi, q in zip(b, Q)) - math.log(r)
def golden(f, lo, hi, mx=True, it=200):
    g = (math.sqrt(5)-1)/2
    for _ in range(it):
        a1 = hi - g*(hi-lo); a2 = lo + g*(hi-lo)
        if (f(a1) > f(a2)) == mx: hi = a2
        else: lo = a1
    return (lo+hi)/2
def gridmax(f, lo, hi, N=200000):
    best = max(((f(lo + (hi-lo)*k/N), lo + (hi-lo)*k/N) for k in range(1, N)), key=lambda t: t[0])
    x = golden(f, best[1]-(hi-lo)/N, best[1]+(hi-lo)/N, True)
    return f(x), x
roots = sorted([3, 2, 4, 2.4] + [(102+s*math.sqrt(102**2-4*17*144))/34 for s in (1, -1)] + [(108+s*math.sqrt(108**2-4*19*144))/38 for s in (1, -1)])
print('roots of Q_i:', [round(r, 4) for r in roots])
a23 = gridmax(logF, 2, 3); a34 = gridmax(logF, 3, 4)
rs = golden(logG, 0.5, 10, False); bb = logG(rs)
a = max(a23[0], a34[0])
print('a on [2,3] = %.10f at %.5f; on [3,4] = %.10f at %.5f' % (a23[0], a23[1], a34[0], a34[1]))
print('b = %.10f at r* = %.5f; sigma/rho = %.7f' % (bb, rs, (1+bb)/(-(1+a))))
def phi(r): return sum(bi*sum(r/(r+rho) for rho in rts) for bi, rts in zip(b, [[3], [2], [4], [2.4], roots[1:2]+roots[6:7], roots[0:1]+roots[5:6]]))
# recompute root groups properly
grp = [[3.0], [2.0], [4.0], [2.4], [(102+s*math.sqrt(102**2-4*17*144))/34 for s in (1, -1)], [(108+s*math.sqrt(108**2-4*19*144))/38 for s in (1, -1)]]
def phi(r): return sum(bi*sum(r/(r+rho) for rho in g) for bi, g in zip(b, grp))
lo, hi = rs, 20.0
for _ in range(200):
    mid = (lo+hi)/2
    if phi(mid) < 1 + 8/200: lo = mid
    else: hi = mid
R = lo
E = lambda r: sum(math.log(abs(pev(q, -r))) for q in Q)
print('phi(r*) = %.9f; R(200) = %.5f; log E(R) = %.4f; log G(R) = %.5f' % (phi(rs), R, E(R), logG(R)))
# K integral
def kint(x):
    vals = [abs(pev(q, x)) for q in Q]
    if min(vals) == 0: return 0.0
    return math.exp(sum(max(26*bi*math.log(t), (26*bi-1)*math.log(t)) for bi, t in zip(b, vals)) - 27*math.log(x))
def simpson(f, lo, hi, N=200000):
    h = (hi-lo)/N; s = f(lo+1e-12) + f(hi-1e-12)
    for k in range(1, N): s += (4 if k % 2 else 2)*f(lo+k*h)
    return s*h/3
K1 = simpson(kint, 2, 3); K2 = simpson(kint, 3, 4)
print('K on [2,3] = %.6e, on [3,4] = %.6e (report: <= 8.9212e-18, larger interval)' % (K1, K2))
# exact c_n and the R4 bounds
def polymul(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q): out[i+j] += x*y
    return out
def Hn(n, pref=7):
    P = [12**pref]
    for bi, q in zip(b, Q):
        m = math.floor(bi*n + 1e-12)
        for _ in range(m): P = polymul(P, q)
    return P
bad = []; worst_lo = 1e9; worst_up = 1e9; worst_mode = 0
for n in list(range(8, 61)) + [100, 150, 200, 201, 202, 250, 300]:
    P = Hn(n); D = len(P)-1
    cn = P[n]
    assert D >= 2*n-7 and D <= 2*n
    signs_alt = all((P[j] > 0) == ((D - j) % 2 == 0) for j in range(D+1))
    if not signs_alt: bad.append(('sign', n))
    # integrality condition 12^(n-j) | c_j
    if any(P[j] % 12**(n-j) for j in range(n)): bad.append(('12-adic', n))
    absP = [abs(c) for c in P]
    # mean-n radius r_n by bisection on mean of the Bernoulli law
    def mean(r):
        lw = [math.log(c) + j*math.log(r) for j, c in enumerate(absP)]
        M = max(lw); w = [math.exp(x-M) for x in lw]; s = sum(w)
        return sum(j*x for j, x in enumerate(w))/s, w, s
    lo2, hi2 = 1e-3, 1e3
    for _ in range(200):
        mid = math.sqrt(lo2*hi2)
        if mean(mid)[0] < n: lo2 = mid
        else: hi2 = mid
    rn = lo2; mu, w, s = mean(rn)
    mode = max(range(D+1), key=lambda j: w[j])
    if mode != n: worst_mode += 1; bad.append(('mode', n, mode))
    logc = math.log(abs(cn))
    up = 7*math.log(12) + n*logG(rn)                       # upper bound with r = r_n
    lowb = 7*math.log(12) + n*logG(rn) - math.log(2*n+1) - E(rn)
    worst_up = min(worst_up, up - logc); worst_lo = min(worst_lo, logc - lowb)
    if n >= 200 and not (rs - 1e-9 <= rn <= R + 1e-9): bad.append(('r_n range', n, rn))
print('exact c_n tests: failures', bad[:10])
print('min slack log(upper) - log|c_n| = %.4f; min slack log|c_n| - log(lower) = %.4f' % (worst_up, worst_lo))
# ratio bound at n = 202..300 step
for n in (202, 250, 300):
    cn, cm = abs(Hn(n)[n]), abs(Hn(n-1)[n-1])
    dn_ratio = math.lcm(*range(1, n+1)) // math.lcm(*range(1, n))
    lhs = math.log(dn_ratio * cn / cm); rhs = math.log(n*(2*n-1)) + E(R) + logG(R)
    print(' n=%d log(|q_n|/|q_{n-1}|) = %.3f <= bound %.3f : %s' % (n, lhs, rhs, lhs <= rhs))
