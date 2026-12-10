# Build the covering certificate for a mode and replay it on literal integers.
import sys, math
sys.path.insert(0,'.')
from cover import descent, L3
mode=sys.argv[1]; B=float(sys.argv[2]); cap=int(sys.argv[3]); strict_odd = len(sys.argv)>4
level=[(a,1,1) for a in range(1,7)]; cert=[]
for d in range(12):
    rest=[]
    for (a,p,q) in level:
        w=descent(a,p,q,mode,B,cap)
        if w is None: rest.append((a,p,q))
        else: cert.append((a,2**p*3**q,w))
    if not rest: break
    level=[]
    for (a,p,q) in rest:
        S=2**p*3**q
        if p<=q*L3: level+= [(a,p+1,q),(a+S,p+1,q)]
        else: level+= [(a,p,q+1),(a+S,p,q+1),(a+2*S,p,q+1)]
else: sys.exit("not covered")
def step(n,L):
    if L=='o': return 3*n+1 if n&1 else None
    if L=='h': return n>>1 if n%2==0 else None
    if L=='d': return 2*n
    if L=='r': return (n-1)//3 if (n%3==1 and ((n-1)//3)&1) else None
    if L=='t':
        if n%3: return None
        w=n//3
        if mode=='unit' and w%3==0: return None
        if strict_odd and w%2==0: return None
        return w
    if L=='T':
        if mode=='unit' and n%3==0: return None
        if strict_odd and n%2==0: return None
        return 3*n
def run(n,w):
    for L in w:
        n=step(n,L)
        if n is None: return None
    return n
# coverage check: density sums to 1 and every n in 1..N lies in exactly one class
from fractions import Fraction
print("classes",len(cert),"density",sum(Fraction(1,S) for a,S,w in cert))
bad=0; exc=[]
for (a,S,w) in cert:
    for j in range(0,3000):
        n=a%S+S*j
        if n==0: continue
        m=run(n,w)
        if m is None: bad+=1; print("GUARD FAIL",a,S,w,n); break
        if m>=n: exc.append((n,m,a,S))
print("guard failures",bad,"non-descending instances",exc)
N=200000; cnt=[0]*(N+1)
for (a,S,w) in cert:
    for n in range(a%S,N+1,S): cnt[n]+=1
print("every n in 1..N in exactly one class:",all(c==1 for c in cnt[1:]))
for (a,S,w) in sorted(cert,key=lambda c:(c[1],c[0])):
    # affine map: m = (num*n + c)/den
    n1=a%S+S*5; n2=a%S+S*6; m1=run(n1,w); m2=run(n2,w)
    from fractions import Fraction as F
    rho=F(m2-m1,n2-n1); delta=F(m1)-rho*n1
    print(f"n = {a%S} mod {S}: {w}  -> ({rho.numerator} n + {delta*rho.denominator}) / {rho.denominator}" if delta.denominator in (1,rho.denominator) or True else "")
