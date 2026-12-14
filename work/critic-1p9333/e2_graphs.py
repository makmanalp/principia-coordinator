# Sections 11-12 of anton's "Angular energy across Collatz scales": own recomputation of the graph degree.
# (A) sublattices Gamma of Z^4 of index m containing a fixed primitive x  <->  index-m sublattices of Z^3 (HNF).
# (B) for each quotient type G: N_G (number of Gamma), #Surj(Z^3->G), |Aut G| = #Surj/N_G, |End G|.
# (C) degree bound at index m: sum_G N_G*|End G|, compared with m^3 and with exact count for primes p(p^2+p+1).
# (D) exact brute-force count of self-dual lattices L (L = B^{-1}Z^4, B in Sp4(Q)) with e1 in L and
#     [Z^4 : L cap Z^4] = m, for small m.
# (E) Haar volume of {e^{x+y} <= T} in Sp4(R) in KAK coordinates.
import math, itertools, sys
from fractions import Fraction as Fr
from math import gcd

def snf3(d1, d2, d3, a, b, c):
    # lattice basis rows (d1,a,b),(0,d2,c),(0,0,d3): invariant factors via determinantal divisors
    M = [[d1, a, b], [0, d2, c], [0, 0, d3]]
    g1 = 0
    for r in M:
        for v in r: g1 = gcd(g1, v)
    g2 = 0
    for i, j in itertools.combinations(range(3), 2):
        for k, l in itertools.combinations(range(3), 2):
            g2 = gcd(g2, M[i][k]*M[j][l] - M[i][l]*M[j][k])
    g3 = d1*d2*d3
    return (g1, g2//g1, g3//g2)   # s1 | s2 | s3

def gen_triples(s):
    # number of generating triples of G = Z/s1 x Z/s2 x Z/s3 = #Surj(Z^3 -> G): via Hall / p-part product
    s = [x for x in s if x > 1]
    m = 1
    for x in s: m *= x
    if m == 1: return 1
    # #Surj(Z^3->G) = |G|^3 * prod_p prod_{i=0}^{r_p-1} (1 - p^{i-3})  where r_p = rank of G/pG
    num = Fr(m**3)
    for p in set(pf(m)):
        r = sum(1 for x in s if x % p == 0)
        for i in range(r): num *= (1 - Fr(p**i, p**3))
    assert num.denominator == 1
    return int(num)

def pf(n):
    out = []; p = 2
    while p*p <= n:
        while n % p == 0: out.append(p); n //= p
        p += 1
    if n > 1: out.append(n)
    return out

def brute_gen_triples(s):
    # direct count (for cross-checking the formula on small groups)
    s = list(s); els = list(itertools.product(*[range(x) for x in s])); m = len(els)
    cnt = 0
    for t in itertools.product(els, repeat=3):
        H = {tuple(0 for _ in s)}; frontier = list(H)
        while frontier:
            new = []
            for h in frontier:
                for g in t:
                    y = tuple((h[i]+g[i]) % s[i] for i in range(len(s)))
                    if y not in H: H.add(y); new.append(y)
            frontier = new
        if len(H) == m: cnt += 1
    return cnt

def endo(s):
    e = 1
    for x in s:
        for y in s: e *= gcd(x, y)
    return e

print("(B0) cross-check formula for #Surj(Z^3->G) by brute force on small groups")
for s in [(1,1,2),(1,1,4),(1,2,2),(2,2,2),(1,1,6),(1,2,4),(1,3,3),(1,1,9),(1,2,6)]:
    b = brute_gen_triples(s); f = gen_triples(s); print("  G=%s brute=%d formula=%d %s" % (s, b, f, "ok" if b == f else "MISMATCH"))
    assert b == f

MMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 120
worst_ratio = 0; worst_deg = 0; rows = []
for m in range(1, MMAX+1):
    types = {}
    for d1 in range(1, m+1):
        if m % d1: continue
        for d2 in range(1, m//d1+1):
            if (m//d1) % d2: continue
            d3 = m//(d1*d2)
            for a in range(d2):
                for b in range(d3):
                    for c in range(d3):
                        t = snf3(d1, d2, d3, a, b, c)
                        types[t] = types.get(t, 0) + 1
    tot = sum(types.values()); deg = 0; ok = True
    for t, NG in types.items():
        sur = gen_triples(t)
        assert sur % NG == 0, (m, t)
        aut = sur // NG
        en = endo(t)
        assert NG * aut <= m**3
        # paper: |Aut|/|End| >= prod_p (1-1/p)^3
        lb = Fr(1)
        for p in set(pf(m)): lb *= (1 - Fr(1, p))**3
        assert Fr(aut, en) >= lb, (m, t, aut, en)
        worst_ratio = max(worst_ratio, en/aut)
        deg += NG * en
    worst_deg = max(worst_deg, deg/m**3)
    rows.append((m, tot, len(types), deg, deg/m**3))
print("(A-C) m <= %d: every type passes N_G*|Aut G| = #Surj <= m^3 and |Aut|/|End| >= prod_p(1-1/p)^3" % MMAX)
print("  max |End G|/|Aut G| = %.3f ; max over m of [sum_G N_G |End G|]/m^3 = %.3f" % (worst_ratio, worst_deg))
for m, tot, nt, deg, r in rows:
    if m in (2,3,4,5,6,7,8,9,12,16,30,60,64,96,120): print("  m=%3d  #Gamma=%6d  types=%d  bound sum N_G|End G|=%9d  /m^3=%.3f" % (m, tot, nt, deg, r))

# (D) exact count of self-dual L through e1 with [Z^4:L cap Z^4]=m, small m.
# L is determined by Gamma = L cap Z^4 (index m, contains e1) and a subgroup L/Gamma of Gamma^#/Gamma of order m,
# meeting Z^4/Gamma trivially, isotropic for omega. Work in (1/m)Z^4 / mZ^4 scaled: vectors k in (Z/m^2)^4 meaning k/m mod mZ^4.
J = [[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]]
def om(x, y):
    return x[0]*y[1]-x[1]*y[0]+x[2]*y[3]-x[3]*y[2]
def hnf4(m):
    for d in itertools.product(range(1, m+1), repeat=4):
        if d[0]*d[1]*d[2]*d[3] != m: continue
        for off in itertools.product(*[range(d[1]), range(d[2]), range(d[2]), range(d[3]), range(d[3]), range(d[3])]):
            a,b,c,e,f,g = off
            yield [[d[0],a,b,e],[0,d[1],c,f],[0,0,d[2],g],[0,0,0,d[3]]]
def in_lattice(B, v):
    # B upper-triangular row basis; solve integer combination
    v = list(v); 
    for i in range(4):
        if v[i] % B[i][i]: return False
        q = v[i]//B[i][i]
        for j in range(4): v[j] -= q*B[i][j]
    return True
def count_L(m):
    total = 0
    for B in hnf4(m):
        if not in_lattice(B, (1,0,0,0)): continue
        # Gamma^# / Z^4 : classes y = k/m, k in (Z/m)^4, with omega(k, b_i) = 0 mod m for all basis rows b_i
        dual = [k for k in itertools.product(range(m), repeat=4) if all(om(k, b) % m == 0 for b in B)]
        assert len(dual) == m
        # coset reps of Z^4/Gamma
        reps = [z for z in itertools.product(range(B[0][0]), range(B[1][1]), range(B[2][2]), range(B[3][3]))]
        assert len(reps) == m
        # elements of Gamma^#/Gamma: (k, z) -> vector (k + m z)/m ; canonical form: reduce integer vector k+m z modulo m*Gamma
        def canon(w):
            w = list(w)
            for i in range(4):
                q = w[i] // (m*B[i][i])
                for j in range(4): w[j] -= q*m*B[i][j]
            return tuple(w)
        els = set(canon([k[i]+m*z[i] for i in range(4)]) for k in dual for z in reps)
        assert len(els) == m*m
        els = sorted(els)
        integral = set(e for e in els if all(x % m == 0 for x in e))   # Z^4/Gamma
        # enumerate subgroups of order m generated by <= 3 elements, isotropic, meeting 'integral' trivially
        def span(gens):
            H = {canon((0,0,0,0))}; fr = list(H)
            while fr:
                nw = []
                for h in fr:
                    for g in gens:
                        y = canon([h[i]+g[i] for i in range(4)])
                        if y not in H:
                            H.add(y); nw.append(y)
                            if len(H) > m: return None
                fr = nw
            return frozenset(H)
        found = set()
        zero = canon((0,0,0,0))
        nonint = [e for e in els if e not in integral]
        cyc = {}
        for g in nonint:
            H = span([g])
            if H is None: continue
            cyc[g] = H
        def good(H):
            if len(H) != m: return False
            if any(e in integral and e != zero for e in H): return False
            # isotropic: omega(x,y)/m^2 integer
            Hl = list(H)
            return all(om(x, y) % (m*m) == 0 for x in Hl for y in Hl)
        for g, H in cyc.items():
            if good(H): found.add(H)
        # non-cyclic quotients (rank 2 or 3): only needed when m not squarefree
        if any(m % (p*p) == 0 for p in set(pf(m))):
            cl = list(cyc.items())
            for (g1, H1), (g2, H2) in itertools.combinations(cl, 2):
                if len(H1)*len(H2) < m: continue
                H = span([g1, g2])
                if H is not None and good(H): found.add(H)
            if m % 8 == 0 or m % 27 == 0:
                for (g1,_),(g2,_),(g3,_) in itertools.combinations(cl, 3):
                    H = span([g1,g2,g3])
                    if H is not None and good(H): found.add(H)
        total += len(found)
    return total
print("(D) exact number of symplectic self-dual lattices L with e1 in L and [Z^4 : L cap Z^4] = m")
for m in (2, 3, 4, 5, 6):
    c = count_L(m)
    extra = "  p(p^2+p+1)=%d" % (m*(m*m+m+1)) if m in (2,3,5) else ""
    b = [r for r in rows if r[0] == m][0][3]
    print("  m=%d exact=%d  paper-style bound=%d  m^3=%d%s" % (m, c, b, m**3, extra))

# (E) Haar volume: density prod sinh over positive roots x-y, x+y, 2x, 2y on x>=y>=0, x+y<=log T
def vol(T, n=1500):
    Ls = math.log(T); tot = 0.0; h = Ls/n
    for i in range(n):
        s = (i+0.5)*h           # s = x+y
        k = 200; hx = (s/2)/k
        for j in range(k):
            x = s/2 + (j+0.5)*hx; y = s-x
            tot += math.sinh(x-y)*math.sinh(x+y)*math.sinh(2*x)*math.sinh(2*y)*hx*h
    return tot
print("(E) KAK volume of {e^(x+y) <= T} with density sinh(x-y)sinh(x+y)sinh(2x)sinh(2y):")
for T in (10, 100, 1000, 10000):
    v = vol(T); print("  T=%6d  vol/T^4 = %.6f" % (T, v/T**4))
