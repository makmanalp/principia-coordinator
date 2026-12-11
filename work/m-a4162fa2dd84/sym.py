"""symbolic forced-step tracker for row 314, a=22 (Gamma=12). arm = 2^k 3^j n + c (c rational, odd denominator)"""
from fractions import Fraction as F
import sys
G=12
def T(c):
    if c.numerator % 2: return (3*c+1)/2, 1
    return c/2, 0
def track(name, k, j, c, extra=40):
    c = F(c); s=0; o=0
    for _ in range(k):
        c, d = T(c); o += d; s+=1
    # now 3^(j+o) n + c ; n = (2^V w - 1)/3^G
    e = j+o-G; g = c - F(3)**e
    out = f"{name}: after {s} steps ({o} odd): 3^{j+o} n + {c} = 3^{e} 2^V w + {g}; then: "
    path=[]; oo=0
    for i in range(extra):
        path.append(str(g))
        if g in (F(-1), F(1), F(2)) : break
        g, d = T(g); oo+=d
    out += " -> ".join(path) + f"   [{len(path)-1} steps, {oo} odd] => 3^{e+oo} 2^(V-{len(path)-1}) w + {g}"
    print(out)
arms = {
 'B': (26,-2,F(2,9)), 'U=9B-1': (26,0,1),
 'h1=3*2^21n+148': (21,1,148), '9h1-1': (21,3,1331),
 'h2=B-1728': (26,-2,F(-15550,9)), '9h2-1': (26,0,-15551),
 'h3=3*2^20n-236': (20,1,-236), '9h3-1': (20,3,-2125),
}
for nm,(k,j,c) in arms.items(): track(nm,k,j,c)
