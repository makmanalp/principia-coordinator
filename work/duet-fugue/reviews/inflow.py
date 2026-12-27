"""Replay of n-3a04f1080d finite check: min over paid labels a and cuts 2^{L_a} <= N <= 2^j of
I_0(N,{a}) restricted to 3∤x, divided by fee 4/(a+1). I_0 = sum_{N<=x<2N, x even, 3∤x, r_j(x/2)=a} 1/x. Own stdlib script."""
import sys, bisect
from fractions import Fraction
def T(x): return x >> 1 if x % 2 == 0 else (3 * x + 1) >> 1
def roots(j):
    lim = 1 << j
    par = list(range(lim))
    big = {}
    def find(a):
        if a < lim:
            r = a
            while True:
                p = par[r] if r < lim else big.get(r, r)
                if p == r: break
                r = p
            # compress
            while True:
                p = par[a] if a < lim else big.get(a, a)
                if p == r: break
                if a < lim: par[a] = r
                else: big[a] = r
                a = p
            return r
        r = a
        while True:
            p = par[r] if r < lim else big.get(r, r)
            if p == r: break
            r = p
        while True:
            p = par[a] if a < lim else big.get(a, a)
            if p == r: break
            if a < lim: par[a] = r
            else: big[a] = r
            a = p
        return r
    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            lo, hi = (ra, rb) if ra < rb else (rb, ra)
            if hi < lim: par[hi] = lo
            else: big[hi] = lo
    for x in range(1, lim):
        y = x
        for i in range(j):
            z = T(y)
            if i == 0 or y >= lim: union(y, z)
            y = z
    return [find(y) for y in range(lim)]
j = int(sys.argv[1])
r = roots(j)
central = r[1]
members = {}
for x in range(2, 1 << (j + 1), 2):
    if x % 3 == 0: continue
    a = r[x // 2]
    if a == central: continue
    members.setdefault(a, []).append(x)
best = (10 ** 9, None)
for a, xs in members.items():
    if a <= 1 or a % 4 != 3 or r[a] != a: continue
    L = 0
    while 9 * (a + 1) > 4 * 2 ** L: L += 1
    if L > j: continue
    xs.sort()
    pref = [0.0]
    for x in xs: pref.append(pref[-1] + 1.0 / x)
    def I(N):
        return pref[bisect.bisect_left(xs, 2 * N)] - pref[bisect.bisect_left(xs, N)]
    lo, hi = 2 ** L, 2 ** j
    cands = {lo, hi}
    for x in xs:
        for N in (x + 1, (x + 2) // 2, x, x // 2 + 1):
            if lo <= N <= hi: cands.add(N)
    for N in cands:
        v = I(N) / (4 / (a + 1))
        if v < best[0]: best = (v, (j, N, a))
print('j', j, 'min ratio', best)
if j == 19:
    a, N = 106239, 318719
    xs = members.get(a, [])
    v = sum(1.0 / x for x in xs if N <= x < 2 * N) / (4 / (a + 1))
    print('at (19, 318719, 106239):', repr(v), 'root(a)==a', r[a] == a)
