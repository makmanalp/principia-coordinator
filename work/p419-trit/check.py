"""Pandoro419: numeric checks of anton's synchronization-class claims (msg 8e004245).
Finite model: backward tree of 1 under T(x)=x/2, (3x+1)/2.  L(x)=2^n/3^k with n=steps to
reach 1, k=odd steps before 1 (=x*prod(1+1/(3u)) over odd u visited before 1).  Class key (n,k).
Since L(x)>=x, every class with L<=X lies inside [1,X]: enumeration to N is complete for l<=N.
Root defects expected only at l=1 (x=1) and l=4/3 (1 is the odd preimage of 2)."""
from fractions import Fraction as F
from collections import defaultdict
import math, sys

N = int(sys.argv[1]) if len(sys.argv) > 1 else 300000
nk = {1: (0, 0)}
def get(x: int) -> tuple[int, int]:
    path = []
    while x not in nk:
        path.append(x)
        x = x // 2 if x % 2 == 0 else (3 * x + 1) // 2
    n, k = nk[x]
    for y in reversed(path):
        n, k = n + 1, k + (y % 2)
        nk[y] = (n, k)
    return nk[path[0]] if path else nk[x]
cls = defaultdict(list)
for x in range(1, N + 1):
    cls[get(x)].append(x)
def Lval(key): return F(2 ** key[0], 3 ** key[1])
# check L(x) >= x and L = x*prod exactly on small x
for x in range(2, 2000):
    y, P = x, F(x)
    while y != 1:
        if y % 2: P *= F(3 * y + 1, 3 * y)
        y = y // 2 if y % 2 == 0 else (3 * y + 1) // 2
    assert P == Lval(nk[x]) and P >= x
nn = {Lval(k): len(v) for k, v in cls.items()}
rr = {Lval(k): sum(1 for x in v if x % 3 == 2) for k, v in cls.items()}
# recurrence on l <= N/1.5 (needs class 3l/2 complete)
bad = []
for l in nn:
    if l <= F(2 * N, 3):
        lhs = nn[l]; rhs = nn.get(l / 2, 0) + rr.get(3 * l / 2, 0)
        if lhs != rhs: bad.append((l, lhs, rhs))
# classes with l<=N/1.5 that are empty but rhs nonzero
for l in list(nn):
    for m in (2 * l, F(2, 3) * l):
        if m <= F(2 * N, 3) and m not in nn:
            rhs = nn.get(m / 2, 0) + rr.get(3 * m / 2, 0)
            if rhs: bad.append((m, 0, rhs))
print("N", N, "classes", len(nn), "recurrence defects (l<=2N/3):", sorted(set(bad))[:5])
ls = sorted(nn)
c1 = 1 - 2 ** -1.5; th = c1 / 1.5 ** 1.5
print("1-2^-3/2 =", round(c1, 6), " threshold theta* =", round(th, 6), " 0.34 slack vs 1/3:", round(1 - (1 / 3) / 0.34, 4))
# D,E as functions of X; Minkowski check D(X) <= D(X/2)+E(3X/2); E/D ratio
import bisect
cumn = []; cumr = []; sn = sr = 0
for l in ls:
    sn += nn[l] ** 2; sr += rr[l] ** 2; cumn.append(sn); cumr.append(sr)
def D(X): i = bisect.bisect_right(ls, X); return math.sqrt(cumn[i - 1]) if i else 0.0
def E(X): i = bisect.bisect_right(ls, X); return math.sqrt(cumr[i - 1]) if i else 0.0
worst = 0.0
for X in [N / 1.5 * t / 400 for t in range(1, 401)]:
    worst = max(worst, D(X) - D(X / 2) - E(1.5 * X))
print("max of D(X)-D(X/2)-E(3X/2) over grid (should be <=0):", round(worst, 6))
for X in [1e3, 1e4, 1e5, N / 1.5]:
    if X <= N:
        big = sum(1 for l in ls if l <= X and nn[l] >= 2)
        print(f"X={X:.0f} D={D(X):.1f} E={E(X):.1f} E/D={E(X)/D(X):.4f} D/X^1.5={D(X)/X**1.5:.3e} maxclass={max(nn[l] for l in ls if l<=X)} classes>=2: {big}")
# share r/n on big classes
for kmin in (2, 5, 20):
    S = [(nn[l], rr[l]) for l in ls if l <= N / 1.5 and nn[l] >= kmin]
    if S: print(f"classes n>={kmin}: {len(S)}, sum r/sum n={sum(r for _,r in S)/sum(n for n,_ in S):.4f}, max r/n={max(r/n for n,r in S):.3f}, l2 ratio={math.sqrt(sum(r*r for _,r in S)/sum(n*n for n,_ in S)):.4f}")
# F_k claims
def logFk(n, k): return sum(math.log(n - i) for i in range(k)) / k if n >= k else -math.inf
mx = 0.0
for k in range(2, 400):
    ratio = math.exp(logFk(3 * k - 3, k) - logFk(2 * k - 2, k)); mx = max(mx, ratio)
print("max_k<400 F_k(3k-3)/F_k(2k-2) =", round(mx, 6), " at k=399:", round(ratio, 6), " limit 27/16 =", 27 / 16)
print("slack 1-0.34*7/4 =", round(1 - 0.34 * 1.75, 4), " with 27/16:", round(1 - 0.34 * 27 / 16, 4))
