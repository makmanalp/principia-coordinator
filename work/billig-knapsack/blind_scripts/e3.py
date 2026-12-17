# E3: first feasible (k,m) given verification bound X, and the heuristic log2 E(k,m) = log2( C(k,m)/(k*D) ).
from decimal import Decimal as Dc, getcontext
import math
getcontext().prec = 80
LN2 = Dc(2).ln(); LN3 = Dc(3).ln(); ALPHA = LN3/LN2
def cf(x, n):
    out=[]
    for _ in range(n):
        a = int(x); out.append(a); x = 1/(x-a)
    return out
A = cf(ALPHA, 45)
def candidates():
    # convergents and semiconvergents of alpha=log2 3 ; yield (k,m) with k/m > alpha
    p0,q0,p1,q1 = 1,0,A[0],1
    for a in A[1:]:
        for j in range(1,a+1):
            p,q = p0+j*p1, q0+j*q1
            if Dc(p)/Dc(q) > ALPHA: yield (p,q)
        p0,q0,p1,q1 = p1,q1,p0+a*p1,q0+a*q1
def H(p): return -(p*math.log2(p)+(1-p)*math.log2(1-p))
print("rate 1-H(1/log2 3) =", 1-H(1/float(ALPHA)))
def log2binom(n,r):
    return (math.lgamma(n+1)-math.lgamma(r+1)-math.lgamma(n-r+1))/math.log(2)
cands = sorted(set(candidates()), key=lambda t:t[1])
for Xbits in (68,71):
    X = Dc(2)**Xbits
    bound = (1+1/(3*X)).ln()
    print("\nX = 2^%d ; need eps = (k ln2 - m ln3)/m < ln(1+1/(3X))"%Xbits)
    shown=0
    for (k,m) in cands:
        eps = (k*LN2 - m*LN3)/m
        if 0 < eps < bound:
            meps = float(m*eps)
            log2D = float(m*ALPHA) + math.log2(math.expm1(meps))
            l2E = log2binom(k,m) - math.log2(k) - log2D
            theta = float(3*X*(Dc(m)*eps))   # needed sum A(w) >= theta, A in [1,m]
            print("k=%d m=%d  s_min<=%.4g=2^%.2f  m*eps=%.3g  log2 D = k - %.2f  log2 E=%.6g  log10 E=%.6g  rate/k=%.6f  theta=%.4g theta/m=%.3g"%(
                k,m, float(1/(3*eps)), math.log2(float(1/(3*eps))), meps, k-log2D, l2E, l2E*math.log10(2), l2E/k, theta, theta/m))
            shown+=1
            if shown>=6: break
