import json,re,sys
from fractions import Fraction
L='<scratch>/rebooked/x/Collatz/Community/Ledger/'
D=json.load(open('<repo>/work/footprints/donors.json'))
def v(n,p):
    e=0
    while n%p==0: n//=p; e+=1
    return e
def two_adic(fr,a):  # fraction fr as element of Z/2^a
    M=1<<a; return (fr.numerator*pow(fr.denominator,-1,M))%M
# 3-adic classes of h: (r, j) meaning h = r mod 3^j
def B_cong_to_h3(S,C,B0):
    """congruence B=C mod S, B=82+288h; return 3-adic h-class hit on the 2-adic germ B0, or None"""
    a,b=v(S,2),v(S,3)
    if (C-two_adic(B0,a))%(1<<a): return None
    if b<=2:
        return (0,0) if (C-82)%(3**b)==0 else None
    if (C-82)%9: return None
    j=b-2; M=3**j
    return (((C-82)//9)*pow(32,-1,M)%M, j)
def h_cong_to_h3(m,r,h0):
    a,b=v(m,2),v(m,3)
    if (r-two_adic(h0,a))%(1<<a): return None
    return (r%(3**b),b)
# measure of union of 3-adic balls, minus union of other balls
def norm(balls):
    balls=sorted(set(balls),key=lambda x:x[1]); out=[]
    for r,j in balls:
        if not any(j>=jj and r%(3**jj)==rr for rr,jj in out): out.append((r,j))
    return out
def measure(A,E=()):
    A=norm(A); E=norm(E)
    def rec(r,j,A,E):
        # A,E: balls inside ball (r,j)
        if any(jj<=j for _,jj in E): return Fraction(0)
        if any(jj<=j for _,jj in A): 
            if not E: return Fraction(1,3**j)
        if not A: return Fraction(0)
        tot=Fraction(0)
        for d in range(3):
            rr=r+d*3**j
            sub=lambda X:[(x,jj) for x,jj in X if x%(3**(j+1))==rr%(3**(j+1)) or (jj<=j)]
            A2=[(x,jj) for x,jj in A if jj<=j or x%(3**(j+1))==rr]
            E2=[(x,jj) for x,jj in E if jj<=j or x%(3**(j+1))==rr]
            tot+=rec(rr,j+1,A2,E2)
        return tot
    return rec(0,0,A,E)
