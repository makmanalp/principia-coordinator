import sys
from functools import lru_cache
S0,S1,P0,P1=555099,497664,126316090,113246208
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def v(p,n):
    k=0
    while n%p==0: n//=p;k+=1
    return k
def fwd(c,m):
    """yield (i,c_i,m_i,o_i) while forced"""
    i=0;o=0
    yield (0,c,m,0)
    while m%2==0:
        if c%2==0: c//=2;m//=2
        else: c=(3*c+1)//2;m=3*m//2;o+=1
        i+=1
        yield (i,c,m,o)
def back(c,m,n0,lim,J):
    """search preimage (j,x,L) with T^j(x+Lu)=c+mu, 0<x<n0, L<=lim. returns first found (min j)"""
    frontier=[(c,m)]
    for j in range(J+1):
        nf=[]
        for (c1,m1) in frontier:
            if 0<c1<n0 and m1<=lim: return (j,c1,m1)
            # prune: best achievable slope
            k=v(3,m1)
            if m1*2**k > lim*3**k: continue
            nf.append((2*c1,2*m1))
            if m1%3==0 and (2*c1-1)%3==0:
                nf.append(((2*c1-1)//3,2*m1//3))
        frontier=nf
        if not frontier: break
    return None
def cert(A0,A1,n0,lim,J,imax=None):
    best=None
    for (i,c,m,o) in fwd(A0,A1):
        r=back(c,m,n0,lim,J)
        if r:
            return (i,)+r
    return None
def node(a,D,J=40):
    n0=S0+S1*a; B0=P0+P1*a; B1=P1*D
    lim=S1*D
    lo=cert(B0,B1,n0,lim,J)
    up=cert(9*B0-1,9*B1,n0,lim,J)
    return lo,up
def dead(a,D):
    # source forced prefix has a drop
    for (i,c,m,o) in fwd(S0+S1*a,S1*D):
        if 3**o<2**i: return i
    return None
if __name__=="__main__":
    for a in range(12):
        lo,up=node(a,12)
        print(a,lo,up,dead(a,12))
