# Round 2: (iv) Billig's count, Tao's term and E(k,m) at the first two feasible pairs; (L1) injectivity check.
from decimal import Decimal as Dc, getcontext
import math, itertools
getcontext().prec=60
LN2=Dc(2).ln(); LN3=Dc(3).ln(); PI=Dc("3.14159265358979323846264338327950288419716939937510")
def lnfact(n):
    n=Dc(n); return n*n.ln()-n+((2*PI*n).ln())/2+1/(12*n)-1/(360*n**3)
def log2binom(n,r): return (lnfact(n)-lnfact(r)-lnfact(n-r))/LN2
for (k,m) in [(114208327604,72057431991),(217976794617,137528045312)]:
    eps=(k*LN2-m*LN3)/m
    log2D = Dc(m)*LN3/LN2 + ((Dc(m)*eps).exp()-1).ln()/LN2
    paths=log2binom(k-1,m-1)             # Billig: C(k-1,m-1)
    tao=paths-log2D                       # Tao's summand C(a-1,k-1)/q
    mine=tao-Dc(m).ln()/LN2               # C(k,m)/(kD) = C(k-1,m-1)/(mD)
    print("k=%d m=%d"%(k,m))
    print("  log2 #paths C(k-1,m-1) = %.1f   (= k - %.1f)"%(paths, Dc(k)-paths))
    print("  log2 D = %.2f (= k - %.2f);  ceiling 1/(3eps) = 2^%.3f; Sturmian ceiling x0.7213 = 2^%.3f"%(log2D, Dc(k)-log2D, float((1/(3*eps)).ln()/LN2), float((1/(3*eps)).ln()/LN2)+math.log2(1/(2*math.log(2)))))
    print("  Tao summand log2 = %.1f  (log10 %.4e)"%(tao, float(tao)*math.log10(2)))
    print("  necklace version log2 = %.1f  (log10 %.4e); necklace factor 2^-%.2f"%(mine, float(mine)*math.log10(2), float(Dc(m).ln()/LN2)))
    for X,rho in ((68,None),(71,None)):
        tau=float(3*eps*Dc(2)**X)
        print("   X=2^%d: tau=%.4f"%(X,tau))
# Hercher Cor 29 check
alpha=math.log2(3); H=71.884
print("Cor.29 model: tau=%.3f; predicted classes 2^(rho/alpha*H) with rho=1.235: 2^%.1f; cost change per 2^60: %.2f%% (beta*=1.4), %.2f%% (beta*=1.5)"%(1536/3781, 1.235/alpha*H, 100*(2**(H/alpha*1.4/3781)-1),100*(2**(H/alpha*1.5/3781)-1)))
# (L1) injectivity in the project's convention: wordNumerator [] = 0, (a::v) = 3^|v| + 2^a * N(v)
def N(w):
    return 0 if not w else 3**(len(w)-1)+2**w[0]*N(w[1:])
bad=0; tot=0
for L in range(1,6):
    for s in range(L,L+8):
        seen={}
        for w in itertools.product(range(1,9),repeat=L):
            if sum(w)!=s: continue
            tot+=1; n=N(w)
            if n in seen: bad+=1
            seen[n]=w
print("injectivity (same length, same sum, positive gaps): words",tot,"collisions",bad)
