"""Replay of n-a0132365e1 Thm 4 example: U = T except U(589)=1046. Compare C_{L,j} and deletion numbers d_{s,j}(N). Own stdlib script."""
import sys
def T(x): return x >> 1 if x % 2 == 0 else (3 * x + 1) >> 1
def U(x): return 1046 if x == 589 else T(x)
def roots(F, j, upto):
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
            z = F(y)
            if i == 0 or y >= lim: union(y, z)
            y = z
    return [find(q) if q > 0 else 0 for q in range(upto)]
def C(rL_unused, rj, L):
    central = rj[1]; best = {}
    for n in range(1, (1 << L) // 9 + 1):
        a, b = rj[n], rj[9 * n - 1]
        if a == b: continue
        for v in (a, b):
            if v != central: best[v] = min(best.get(v, n), n)
    return sum(1 / n for n in best.values())
def deletions(rs, rj, s):
    from collections import defaultdict
    cb = defaultdict(int); cs = defaultdict(int); best = defaultdict(int); dele = 0; out = []
    for N in range(1, 1 << s):
        Cc, c = rj[N], (rj[N], rs[N])
        cb[Cc] += 1; cs[c] += 1
        if cs[c] > best[Cc]: best[Cc] = cs[c]
        else: dele += 1
        out.append(dele)
    return out
J = int(sys.argv[1])
R = {}
for F, name in ((T, 'T'), (U, 'U')):
    for j in range(6, J + 1):
        R[(name, j)] = roots(F, j, 1 << J)
mismatchC = []; mismatchD = 0; checked = 0
for L in range(6, J + 1):
    for j in range(L, J + 1):
        cT = C(None, R[('T', j)], L); cU = C(None, R[('U', j)], L)
        pred = 1 / 131 if 9 * 524 <= 4 * 2 ** L else 0.0
        if abs((cU - cT) - pred) > 1e-12: mismatchC.append((L, j, cU - cT, pred))
for s in range(6, J + 1):
    for j in range(s, J + 1):
        dT = deletions(R[('T', s)], R[('T', j)], s); dU = deletions(R[('U', s)], R[('U', j)], s)
        checked += len(dT); mismatchD += sum(1 for a, b in zip(dT, dU) if a != b)
print('C^U - C^T mismatches vs 4/(a+1)*[9(a+1)<=4*2^L] with a=523:', mismatchC[:5], len(mismatchC))
print('deletion numbers d_{s,j}(N), N<2^s: compared', checked, 'mismatches', mismatchD)
rU = R[('U', J)]
print('U-root of 589 at stage', J, ':', rU[589], '; U-root of 523:', rU[523], '; T-root of 589:', R[('T', J)][589])
