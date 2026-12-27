# Checks for A. Rossi's #general 76d4591f ("Which lifted squares can survive one full lap?"). Own code (Sonata), exact integers.
# A cycle of the accelerated map with gap word e (length K, sum S, 2^S > 3^K) has odd inputs x_i = N_i / (2^S - 3^K),
# N_i = sum_j 3^(K-1-j) 2^(A_i(j)), A_i(j) = e_i + ... + e_(i+j-1). Lifts Y_{b,j} = 2^(d_b + A_{t_b}(j)) N_{t_b + j}.
import itertools, math, sys
from fractions import Fraction as Fr
def numerators(e):
    K = len(e); out = []
    for i in range(K):
        a = 0; tot = 0
        for j in range(K):
            tot += 3**(K-1-j) * (1 << a); a += e[(i+j) % K]
        out.append(tot)
    return out
def cum(e, t, j):
    K = len(e); return sum(e[(t+i) % K] for i in range(j))
def face_ok(e, N, ts, ds):
    K = len(e)
    for j in range(K):
        Y = [Fr(2)**(ds[b] + cum(e, ts[b], j)) * N[(ts[b] + j) % K] for b in range(4)]
        if Y[0] + Y[3] != Y[1] + Y[2]: return False
    return True
def omega(n):
    c = 0; p = 2
    while p*p <= n:
        if n % p == 0:
            c += 1
            while n % p == 0: n //= p
        p += 1
    return c + (1 if n > 1 else 0)
# (1) the control: gaps 32322323, starts 0,6,2,4 on 3x + 25415 from 8059
e = [3, 2, 3, 2, 2, 3, 2, 3]; N = numerators(e); den = 2**sum(e) - 3**len(e)
gg = math.gcd(N[0], den)
print("control: x_0 = %s with 3x + %d (reduced: start %d, d = %d); starts (0,6,2,4), d_b = 0: all face equalities hold:" % (Fr(N[0], den), den//gg, N[0]//gg, den//gg), face_ok(e, N, (0, 6, 2, 4), (0, 0, 0, 0)))
# (2) brute force over primitive necklaces, digits 1-3, lengths 4..9, 2^S > 3^K: every persistent square (order b = 00,01,10,11)
def necklaces(K):
    seen = set()
    for w in itertools.product((1, 2, 3), repeat=K):
        if 2**sum(w) <= 3**K: continue
        rots = [w[i:] + w[:i] for i in range(K)]
        if len(set(rots)) < K: continue                      # not primitive
        mn = min(rots)
        if mn in seen: continue
        seen.add(mn); yield mn
total = 0; with_square = 0; squares = 0; bad_u = 0; bad_g = 0; gs = {}
for K in range(4, 10):
    for e in necklaces(K):
        total += 1
        S = sum(e); g = math.gcd(K, S); p, q = S//g, K//g; N = numerators(e)
        Acum = [cum(e, 0, t) for t in range(K)]
        found = 0
        for t1, t2, t3 in itertools.permutations(range(1, K), 3):           # t00 = 0 by rotation; (t01, t10, t11)
            ts = (0, t1, t2, t3)
            for d3 in range(-S, S + 1):
                # exponents at each date must match as multisets; at date 0 this forces {d01, d10} = {0, d3}
                for d1, d2 in ((0, d3), (d3, 0)):
                    ds = (0, d1, d2, d3)
                    if 1*N[0] + Fr(2)**d3*N[t3] != Fr(2)**d1*N[t1] + Fr(2)**d2*N[t2]: continue
                    if not face_ok(e, N, ts, ds): continue
                    found += 1
                    us = {q*(ds[b] - Acum[ts[b]]) + p*ts[b] for b in range(4)}
                    if len(us) != 1: bad_u += 1
                    if 2 > omega(g) + (1 if g % 4 == 0 else 0): bad_g += 1
        if found: with_square += 1; squares += found; gs[g] = gs.get(g, 0) + 1
print("necklaces tested: %d ; with a persistent square: %d (total squares %d), by g: %s ; violations of 'u constant': %d ; of the bound on r: %d" % (total, with_square, squares, gs, bad_u, bad_g))

# (3) the sharpness construction: K = q g, p = 2q + 1, A_{u+qv} = floor((u+qv) p / q) + f_u(v)
def prime_powers(g):
    out = []; p = 2
    while p*p <= g:
        if g % p == 0:
            a = 1
            while g % p == 0: g //= p; a *= p
            out.append((p, a))
        p += 1
    if g > 1: out.append((g, g))
    return out
def crt(res):      # list of (residue, modulus), pairwise coprime
    x, M = 0, 1
    for r, m in res:
        while x % m != r % m: x += M
        M *= m
    return x % M
def construct(g, q):
    p = 2*q + 1; K = q*g; S = p*g
    pps = prime_powers(g); assert q > len(pps)
    phase = {i + 1: pp for i, pp in enumerate(pps)}                 # nonzero phase u -> exact prime power
    def f(u, v):
        if u not in phase: return 0
        l, R = phase[u]
        if l == 2 and R >= 4: return 1 if (v % R) < R//2 else 0
        return 1 if v % R == 0 else 0
    A = [((u + q*v)*p)//q + f(u, v) for v in range(g) for u in range(q)]     # index i = u + q v
    A.append(S + A[0])
    e = [A[i+1] - A[i] for i in range(K)]
    assert all(x >= 1 for x in e) and sum(e) == S and math.gcd(K, S) == g
    # shifts: one binary coordinate per odd prime power or for 2 exactly; two coordinates for 2^a >= 4
    coords = []
    for l, R in pps:
        if l == 2 and R >= 4: coords.append((R, "pair"))
        else: coords.append((R, "single"))
    r = sum(2 if kind == "pair" else 1 for _, kind in coords)
    starts = {}
    for bits in itertools.product((0, 1), repeat=r):
        res = []; pos = 0
        for R, kind in coords:
            if kind == "single": res.append((bits[pos], R)); pos += 1
            else:
                sh = {(0, 0): 0, (0, 1): 1, (1, 0): 1 + R//2, (1, 1): R//2}[(bits[pos], bits[pos+1])]; res.append((sh, R)); pos += 2
        starts[bits] = q * crt(res)
    return e, starts, r
for g, q in ((4, 2), (6, 3), (8, 2), (12, 3), (12, 4), (20, 3), (60, 4)):
    e, starts, r = construct(g, q); K = len(e); N = numerators(e)
    # least period K
    prim = all(e[i:] + e[:i] != e for i in range(1, K))
    ok = True; faces = 0
    for bits in starts:
        for i in range(r):
            for j in range(i+1, r):
                if bits[i] or bits[j]: continue
                def at(a, b_):
                    t = list(bits); t[i] = a; t[j] = b_; return starts[tuple(t)]
                ts = (at(0, 0), at(0, 1), at(1, 0), at(1, 1)); faces += 1
                if not face_ok(e, N, ts, (0, 0, 0, 0)): ok = False
    print("construction g=%d q=%d: K=%d, S=%d, r=%d = omega(g)+[4|g]=%d, starts distinct: %s, primitive: %s, all %d face equalities at all dates: %s" %
          (g, q, K, sum(e), r, omega(g) + (1 if g % 4 == 0 else 0), len(set(starts.values())) == 2**r, prim, faces, ok))
