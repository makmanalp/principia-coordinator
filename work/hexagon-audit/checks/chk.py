"""Independent finite checks written from the statements (stdlib only). Dingus180, 23 Dec 2026.
A. 02 rotated cuts, Theorem: q >= (1-Gamma) 2^L / (H R) for primitive W=U1E1..UNEN, Gamma<1.
B. 02 family (110)^a(100)^b: H=5, R=52n/5 and bound (2).
C. 04: three-valley family gcd(D,P) > 2^(S/4); census of max log2 gcd / S for primitive r-valley words.
D. 01 Hankel: rank<N iff constant on [1,2X], random internal labels over GF(p); control 5x+1.
"""
import random, sys
from fractions import Fraction as Fr
from math import gcd, log2
random.seed(180)
def PD(w):
    k=sum(w); A=len(w); P=0; j=0
    for s,b in enumerate(w):
        if b: P+=2**s*3**(k-1-j); j+=1
    return P, 2**A-3**k, k, A
def fixpt(w):
    P,D,k,A=PD(w); return Fr(P,D)
def apply(w,x):
    for b in w: x=(3*x+1)/2 if b else x/2
    return x
def primitive(w):
    n=len(w)
    return all(n%d or w!=w[:d]*(n//d) for d in range(1,n))
def checkA(trials):
    bad=0; done=0; minratio=None
    while done<trials:
        N=random.randint(2,5)
        Us=[[random.randint(0,1) for _ in range(random.randint(1,7))] for _ in range(N)]
        Es=[[random.randint(0,1) for _ in range(random.randint(0,3))] for _ in range(N)]
        W=[b for U,E in zip(Us,Es) for b in U+E]
        P,D,k,A=PD(W)
        if k==0 or D<=0 or not primitive(W): continue
        done+=1
        q=D//gcd(P,D); Gam=Fr(3**k,2**A)
        C=[fixpt(U) for U in Us]
        H=max(max(abs(c.numerator),c.denominator) for c in C)
        R=sum(abs(apply(Es[i],C[i])-C[(i+1)%N]) for i in range(N))
        L=min(len(U) for U in Us); B=max(len(E) for E in Es)
        if R<=0: bad+=1; continue
        lhs=Fr(q); b1=(1-Gam)*2**L/(H*R); b2=(1-Gam)*2**L/(3*N*H*H*Fr(3,2)**B)
        if not (lhs>=b1>=b2): bad+=1; print('FAIL A',W,q,b1,b2)
        r=lhs/b1; minratio=r if minratio is None or r<minratio else minratio
    return bad, float(minratio)
print('A: violations, min q/bound1 =',checkA(20000))
# negative control for A: drop primitivity (W=V^2 with U1=V): delta=0 allowed -> R can be 0
V=[1,0,0]; W=V+V; C=[fixpt(V),fixpt(V)]; print('A control (non-primitive (100)^2, pieces V,V): R =',abs(C[0]-C[1])*2,'-> theorem R>0 fails as it should')
# negative control 2: use max piece length instead of min
def ctrl():
    for _ in range(200000):
        N=2; Us=[[random.randint(0,1) for _ in range(random.randint(1,8))] for _ in range(N)]
        W=[b for U in Us for b in U]; P,D,k,A=PD(W)
        if k==0 or D<=0 or not primitive(W): continue
        q=D//gcd(P,D); Gam=Fr(3**k,2**A); C=[fixpt(U) for U in Us]
        H=max(max(abs(c.numerator),c.denominator) for c in C); R=sum(abs(C[i]-C[(i+1)%N]) for i in range(N))
        Lmax=max(len(U) for U in Us)
        if Fr(q)<(1-Gam)*2**Lmax/(H*R): return W,Us,q
print('A control (L:=max piece): counterexample',ctrl())
# B
for n,a,b in [(1,[3],[2]),(2,[3,2],[2,2]),(2,[4,3],[1,2]),(3,[3,4,2],[2,1,2]),(3,[5,5,6],[2,2,3])]:
    W=[x for ai,bi in zip(a,b) for x in [1,1,0]*ai+[1,0,0]*bi]
    P,D,k,A=PD(W)
    if D<=0 or not primitive(W): print('B skip',a,b); continue
    q=D//gcd(P,D); Gam=Fr(3**k,2**A); l=min(a+b)
    print('B',a,b,'q bits',q.bit_length(),'bound ok',Fr(q)>=(1-Gam)*2**(3*l)/(52*n))
# C three valleys
for n in (1,2,3,5):
    U=[1]*(3*n)+[0]*(2*n); V=[0]*(2*n)+[1]*(3*n); W=U+V+V+U
    P,D,k,A=PD(W); g=gcd(P,D); print('C3 n',n,'S',A,'prim',primitive(W),'log2gcd/S %.4f'%(log2(g)/A),'>1/4',g>2**(A//4))
def census(r,Smax):
    best={}
    def rec(parts,left):
        if len(parts)==2*r:
            a=parts[0::2]; b=parts[1::2]; W=[x for ai,bi in zip(a,b) for x in [1]*ai+[0]*bi]
            P,D,k,A=PD(W)
            if not(k<A<2*k) or D<=0 or A<12: return
            if not primitive(W): return
            g=gcd(P,D); v=log2(g)/A
            if v>best.get(A,(0,))[0]: best[A]=(v,a,b)
            return
        for x in range(1,left-(2*r-len(parts)-1)+1): rec(parts+[x],left-x)
    for S in range(12,Smax+1):
        def rec2(parts,left):
            if len(parts)==2*r-1:
                rec(parts+[left],0) if left>=1 else None; return
            for x in range(1,left-(2*r-len(parts)-1)+1): rec2(parts+[x],left-x)
        rec2([],S)
    return best
b2=census(2,44)
print('C2 two-valley primitive: max log2gcd/S by S:',' '.join('%d:%.2f'%(S,b2[S][0]) for S in sorted(b2) if S%4==0))
b3=census(3,30)
print('C3 three-valley primitive: max log2gcd/S by S:',' '.join('%d:%.2f'%(S,b3[S][0]) for S in sorted(b3) if S%2==0))
