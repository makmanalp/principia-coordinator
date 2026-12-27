"""Component charge D_k = C_{k,k} for T (x/2, (3x+1)/2; callers n vs 9n-1) and T' (x/2, (3x-1)/2; callers n vs 9n+1).
Free graph at stage j: x ~ T^i x for x < 2^j, i <= j (CallerMinimumCharge.CardamomFree), root = class minimum.
C_{k,j}: callers eligible at k (9n<=2^k, n>0), classes at j; sum over noncentral classes incident to a nonloop
eligible edge of 1/(smallest incident caller). Own stdlib script."""
import sys
def Tc(x): return x >> 1 if x % 2 == 0 else (3 * x + 1) >> 1
def Tm(x): return x >> 1 if x % 2 == 0 else (3 * x - 1) >> 1
def roots(T, j, query):
    par = {}
    def find(a):
        r = a
        while par.get(r, r) != r: r = par[r]
        while par.get(a, a) != r: par[a], a = r, par.get(a, a)
        return r
    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            if ra < rb: par[rb] = ra
            else: par[ra] = rb
    lim = 1 << j
    for x in range(1, lim):
        y = x
        for i in range(j):
            z = T(y)
            if i == 0 or y >= lim: union(y, z)
            y = z
    return {q: find(q) for q in query}
def C(T, partner, k, j):
    ns = [n for n in range(1, (1 << k) // 9 + 1) if 9 * n + 1 <= (1 << k) + 1]
    q = set(ns) | {partner(n) for n in ns} | {1}
    r = roots(T, j, q)
    central = r[1]
    best = {}
    for n in ns:
        a, b = r[n], r[partner(n)]
        if a == b: continue
        for v in (a, b):
            if v != central:
                best[v] = min(best.get(v, n), n)
    return sum(1 / n for n in best.values()), sorted(best.items())[:4]
for name, T, partner in (('T  (3x+1)', Tc, lambda n: 9 * n - 1), ("T' (3x-1)", Tm, lambda n: 9 * n + 1)):
    for k in range(6, int(sys.argv[1]) + 1):
        Dk, ex = C(T, partner, k, k)
        Ck3, _ = C(T, partner, k, k + 3)
        F = Dk + 4536 * (63 / 64) ** k
        print(f'{name} k={k}: D_k={Dk:.5f}  C_(k,k+3)={Ck3:.5f}  smallest charged classes(root:caller)={ex}', flush=True)

def free_minima(T, j):
    lim = 1 << j
    r = roots(T, j, range(1, lim))
    return sum(1 for a in range(2, lim) if r[a] == a)
if len(sys.argv) > 2:
    for h in range(4, int(sys.argv[2]) + 1):
        print(f'h={h}: free minima a in [2,2^h) at stage h: T {free_minima(Tc, h)}, T\' {free_minima(Tm, h)}; 4(63/32)^h = {4*(63/32)**h:.1f}', flush=True)
