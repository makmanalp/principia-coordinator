"""Pandoro419 check 3: component-like window = classes of the tree of y0 with l <= y0/c (far below the root,
where the recurrence is exact).  Reports argmax D/X^1.5 and E/D inside the window."""
from fractions import Fraction as F
from collections import defaultdict
import math, sys, bisect
y0 = int(sys.argv[1]); c = int(sys.argv[2])
W = F(y0, c)
def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
cls = defaultdict(list)
for x in range(1, int(W) + 1):  # L(x)>=x so window members are <= W
    y, n, k = x, 0, 0
    while y != y0 and y > 2 and n < 3000:
        k += y % 2; y = T(y); n += 1
    if y == y0:
        l = F(y0 * 2 ** n, 3 ** k)
        if l <= W: cls[l].append(x)
ls = sorted(cls); nn = {l: len(cls[l]) for l in ls}; rr = {l: sum(1 for x in cls[l] if x % 3 == 2) for l in ls}
cn = []; cr = []; a = b = 0
for l in ls: a += nn[l] ** 2; b += rr[l] ** 2; cn.append(a); cr.append(b)
def D(X): i = bisect.bisect_right(ls, X); return math.sqrt(cn[i - 1]) if i else 0.0
def E(X): i = bisect.bisect_right(ls, X); return math.sqrt(cr[i - 1]) if i else 0.0
cand = [l for l in ls if l <= W / F(3, 2)]
if not cand: print("empty"); sys.exit()
Xs = max(cand, key=lambda X: D(X) / float(X) ** 1.5)
print(f"y0={y0} window l<=y0/{c}: members={sum(nn.values())} classes={len(ls)} maxclass={max(nn.values())}")
print(f"  argmax D/X^1.5: X*={float(Xs):.1f} n-classes below={bisect.bisect_right(ls,Xs)}; lower E(3X*/2)/D(X*)={E(1.5*Xs)/D(Xs):.3f} (>=0.646 forced only without root); E/D at 3X*/2={E(1.5*Xs)/D(1.5*Xs):.3f}")
print(f"  E/D at top of window={E(W)/D(W):.4f}; sup over window={max(E(Y)/D(Y) for Y in ls):.3f}")
