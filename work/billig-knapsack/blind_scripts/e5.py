# E5: check the Z[t]/(t^m-2) form of the cycle equation:  D * nu_w = (t^k - 3) * sum_i N_i t^{e_i},
# e_i = k(m-1-i) + m a_i, N_i = numerator of the i-th rotation; and Res(t^k-3, t^m-2) = +-D when gcd(k,m)=1.
import random, math
def red(poly, m):
    # reduce dict exp->coef modulo t^m = 2
    out=[0]*m
    for e,c in poly.items():
        q,r=divmod(e,m); out[r]+=c*2**q
    return out
def Nof(pos,m): return sum(3**(m-1-i)*2**a for i,a in enumerate(pos))
def check(k,m,pos):
    D=2**k-3**m
    e=[k*(m-1-i)+m*a for i,a in enumerate(pos)]
    nud={}
    for x in e: nud[x]=nud.get(x,0)+1
    nu=red(nud,m)
    # rotations: i-th rotation starts at odd step i
    Ns=[]
    for i in range(m):
        rot=[(a-pos[i])%k for a in pos[i:]+pos[:i]]
        Ns.append(Nof(rot,m))
    rhs={}
    for i in range(m):
        rhs[e[i]+k]=rhs.get(e[i]+k,0)+Ns[i]
        rhs[e[i]]=rhs.get(e[i],0)-3*Ns[i]
    return [D*x for x in nu]==red(rhs,m)
random.seed(1); ok=0
for _ in range(300):
    k=random.randint(3,30); m=random.randint(1,k)
    if 2**k==3**m: continue
    pos=[0]+sorted(random.sample(range(1,k),m-1))
    assert check(k,m,pos); ok+=1
print("identity D*nu = (t^k-3)*sum N_i t^{e_i} in Z[t]/(t^m-2): verified on",ok,"random words")
# norm via resultant = prod over m-th roots: compute det of multiplication-by-(t^k-3) matrix on Z[t]/(t^m-2)
from fractions import Fraction
def det(Mx):
    n=len(Mx); A=[[Fraction(x) for x in r] for r in Mx]; d=Fraction(1)
    for c in range(n):
        p=next((r for r in range(c,n) if A[r][c]!=0),None)
        if p is None: return 0
        if p!=c: A[c],A[p]=A[p],A[c]; d=-d
        d*=A[c][c]
        for r in range(c+1,n):
            f=A[r][c]/A[c][c]
            if f: A[r]=[x-f*y for x,y in zip(A[r],A[c])]
    return d
for (k,m) in [(8,5),(11,7),(13,8),(19,12),(27,17),(10,6),(12,8)]:
    Mx=[red({j+k:1,j:-3},m) for j in range(m)]
    print("k=%d m=%d gcd=%d  det(mult by t^k-3)=%d   D=%d  D0^g=%d"%(k,m,math.gcd(k,m),det(Mx),2**k-3**m,(2**(k//math.gcd(k,m))-3**(m//math.gcd(k,m)))**math.gcd(k,m)))
