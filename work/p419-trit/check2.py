"""Pandoro419 check 2: rooted trees of y0 as 'near-components' (recurrence exact except root class).
Tests r(l)=n(2l/3)-n(l/3), r(l_min)=0, where argmax_X D(X)/X^1.5 sits, and sup_Y E(Y)/D(Y)."""
from fractions import Fraction as F
from collections import defaultdict
import math, sys, bisect
y0 = int(sys.argv[1]); N = int(sys.argv[2])
def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
memo = {y0: (0, 0)}; NO = (-1, -1)
def get(x):
    path = []
    steps = 0
    while x not in memo:
        path.append(x); x = T(x); steps += 1
        if x == 1 or x == 2 or steps > 5000: res = NO; break
    else: res = memo[x]
    for y in reversed(path):
        if res != NO: res = (res[0] + 1, res[1] + y % 2)
        memo[y] = res
    return memo[path[0]] if path else memo[x]
cls = defaultdict(list)
for x in range(1, N + 1):
    if x == y0 or get(x) != NO: cls[memo[x]].append(x)
nn = {}; rr = {}
for (a, b), v in cls.items():
    l = F(y0 * 2 ** a, 3 ** b); nn[l] = len(v); rr[l] = sum(1 for x in v if x % 3 == 2)
ls = sorted(nn); lmin = ls[0]
print(f"y0={y0} N={N} members={sum(nn.values())} classes={len(ls)} lmin={float(lmin):.3f} r(lmin)={rr[lmin]} n(lmin)={nn[lmin]}")
bad = [l for l in ls if l <= N and rr[l] != nn.get(2 * l / 3, 0) - nn.get(l / 3, 0)]
print("identity r(l)=n(2l/3)-n(l/3) fails at:", [float(b) for b in bad][:5], "(root class y0 is", float(F(y0)), "-> fails at 3*y0/2 expected)")
cn = []; cr = []; a = b = 0
for l in ls: a += nn[l] ** 2; b += rr[l] ** 2; cn.append(a); cr.append(b)
def D(X): i = bisect.bisect_right(ls, X); return math.sqrt(cn[i - 1]) if i else 0.0
def E(X): i = bisect.bisect_right(ls, X); return math.sqrt(cr[i - 1]) if i else 0.0
cand = [l for l in ls if l <= N / 1.5]
Xs = max(cand, key=lambda X: D(X) / float(X) ** 1.5)
print(f"argmax D/X^1.5 at X*={float(Xs):.2f} (D={D(Xs):.2f}); E(3X*/2)/D(3X*/2)={E(1.5*Xs)/D(1.5*Xs):.3f}; E(3X*/2)/D(X*)={E(1.5*Xs)/D(Xs):.3f}")
worst = max(cand, key=lambda Y: E(Y) / D(Y))
print(f"sup_Y E/D = {E(worst)/D(worst):.3f} at Y={float(worst):.2f};  E/D at Y=N/1.5: {E(N/1.5)/D(N/1.5):.4f}")
viol = [float(Y) for Y in cand if E(Y) > 0.34 * D(Y)]
print(f"Y<=N/1.5 with E(Y)>0.34 D(Y): {len(viol)} of {len(cand)}; largest such Y={max(viol) if viol else None}")
