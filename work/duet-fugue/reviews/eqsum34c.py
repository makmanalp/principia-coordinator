"""Replay of n-34c671c1ba checks (own stdlib code)."""
from math import log2, log
from itertools import product

def v2(n): return (n & -n).bit_length() - 1
def U(x):
    y = 3*x+1; e = v2(y); return y >> e, e

# 1. orbit from 27: the six odd inputs with next exponents 1,2 and the sums
orb = []; x = 27
while x != 1:
    y, e = U(x); orb.append((x, e)); x = y
odd = [o for o, _ in orb]
exps = dict(orb)
rows = [((107,155,251),(27,91,395)), ((161,233,377),(41,137,593)), ((121,175,283),(31,103,445))]
for L, R in rows:
    print('row', L, R, 'sums', sum(L), sum(R), 'all on orbit', all(v in exps for v in L+R))
# the columns: apply U to each summand
for a in [(107,155,251,27,91,395)]:
    for v in a:
        y1, e1 = U(v); y2, e2 = U(y1)
        print(v, '->', y1, e1, '->', y2, e2)

# 2. entropy and table exponents
beta = log2(3)
H2 = lambda p: -p*log2(p) - (1-p)*log2(1-p)
print('H2(1/beta)=', H2(1/beta), 'H2(200/317)=', H2(200/317), '3^200<2^317', 3**200 < 2**317)
lhs = 317**(317*20); rhs = (200**200 * 117**117)**20 * 2**(19*317)
print('integer inequality', lhs < rhs)
for p, t, c in [(2,3,.54),(5.053310,6,.20),(14.6,15,.03)]:
    print(p, t, c, .95*c, p/t + c*(.95-1/t))

# 3. rational profile control
def profiles(K, S):
    sig = S / K
    b = [((i+1)*S)//K - (i*S)//K for i in range(K)]
    out = []
    for hs in product((0,1,2), repeat=K-1):
        h = (0,) + hs + (0,)
        e = [b[i] + h[i] - h[i+1] for i in range(K)]
        if min(e) >= 1:
            out.append((h[:K], e))
    return out, b

for K, S in [(5,8),(7,12),(8,13)]:
    P, b = profiles(K, S)
    D = 2**S - 3**K
    nsum = 0; coll = []
    for h, e in P:
        X = []
        for i in range(K):
            tot = 0; acc = 0
            for l in range(K):
                tot += 3**(K-1-l) * 2**acc
                acc += e[(i+l) % K]
            X.append(tot)
        assert all(v % 2 == 1 for v in X)
        for i in range(K):  # recurrence 2^e X_{i+1} = 3 X_i + D
            assert 2**e[i] * X[(i+1) % K] == 3*X[i] + D
        top = 3 * (4*max(X)).bit_length()
        seen = {}
        for i in range(K):
            for j in range(K):
                for d in range(top+1):
                    if d == 0 and j < i: continue
                    if d == 0 and i == j: pass
                    s = X[i] + 2**d * X[j]
                    o = s >> v2(s)
                    nsum += 1
                    seen.setdefault(o, []).append((i, j, d, s))
        for o, lst in seen.items():
            for a in range(len(lst)):
                for c2 in range(a+1, len(lst)):
                    i1, j1, d1, s1 = lst[a]; i2, j2, d2, s2 = lst[c2]
                    if {i1, j1} & {i2, j2}: continue
                    coll.append((''.join(map(str, h)), ''.join(map(str, e)), lst[a], lst[c2]))
    print((K, S), 'profiles', len(P), 'D', D, 'sums', nsum, 'disjoint collisions', len(coll))
    for c3 in coll[:5]: print('  ', c3)
