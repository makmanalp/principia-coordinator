# For n in X_0 of size L (stay-up through the clock): remainder E_L(n) = T^L(n) - 3^a n / 2^L obeys
#   C(1-(2/3)^a) <= E <= C * n * ((1+1/(3n))^a - 1)   (Rozier-Terracol Thm 2.4 lower, Thm 4.2 upper with h >= n)
# so T^L(n) = floor(3^a n / 2^L) + e with a small integer e.
from fractions import Fraction as F
from collections import Counter
def T(n): return (3*n+1)//2 if n & 1 else n//2
for L in (12, 16, 20):
    cnt = 0; es = Counter(); viol = 0; mx = 0
    for n in range(2**(L-1)+1, 2**L, 2):
        x = n; a = 0; ok = True
        for i in range(L):
            if x & 1: a += 1
            x = T(x)
            if x < n: ok = False; break
        if not ok: continue
        cnt += 1
        C = F(3**a, 2**L); E = x - C*n
        lo = C*(1 - F(2,3)**a); hi = C*n*((1+F(1,3*n))**a - 1)
        if not (lo <= E <= hi): viol += 1
        e = x - (3**a*n)//2**L; es[e] += 1
        mx = max(mx, float(E/(C*a/3)))
    print("L", L, "odd members", cnt, "violations", viol, "distinct e", len(es), "max e", max(es), "max E/(C a/3)", round(mx,4))
