# Pandoro133: one-level (S<1) lift of n-683328858e, exact checks. stdlib only.
# For coprime (p,q), 3^q<2^p<=4^q: Christoffel cycle A_i=ceil(i p/q) of 3x+c, c=(2^p-3^q)/g.
# Checks: S=1-1/q; h=0 so f_{t,i}=2^[u_i<t/q] for all q lifts; identity (1); windows of length L
# number <=L+1; residues mod 3^L decode y; q<=L+1; 3^(q-2)<=max y<4c/(2^rho-3); c=1 never integral.
from fractions import Fraction as F
from math import gcd, log2, ceil
a=log2(3)
def cdiv(n,d): return -((-n)//d)
bad=0; rows=0; c1=0
for q in range(1,61):
    for p in range(ceil(q*a),2*q+1):
        if gcd(p,q)!=1 or 2**p<=3**q: continue
        A=[cdiv(i*p,q) for i in range(q+1)]
        e=[A[i+1]-A[i] for i in range(q)]
        num=sum(3**(q-1-i)*2**A[i] for i in range(q)); den=2**p-3**q
        g=gcd(num,den); c=den//g
        if c==1 and q>1: c1+=1   # would be an integral 3x+1 Christoffel cycle
        x=[0]*q; x[0]=num//g
        for i in range(q-1): 
            assert (3*x[i]+c)%2**e[i]==0; x[i+1]=(3*x[i]+c)>>e[i]
        assert 3*x[q-1]+c==2**e[q-1]*x[0]
        D=[F(A[i])-F(i*p,q) for i in range(q)]
        S=max(D)-min(D); assert S==F(q-1,q), (p,q,S)
        u=[F(cdiv(i*p,q))-F(i*p,q) for i in range(q)]   # = D since A_i=ceil(i rho), min D=0
        jt={}
        for j in range(q): jt[(j*p)%q]=j
        b=[cdiv((i+1)*p,q)-cdiv(i*p,q) for i in range(q)]
        f=lambda t,i: 2**(1 if u[i%q]<F(t,q) else 0)
        y=lambda t,i: f(t,i)*x[(i+jt[t])%q]
        for t in range(q):
            for i in range(q):
                assert 2**b[i]*y(t,i+1)==3*y(t,i)+c*f(t,i)
        i=0; Y=[y(t,i) for t in range(q)]; mx=max(Y)
        assert len(set(Y))==q
        L=1
        while 3**L<=mx: L+=1
        W=[tuple(f(t,i-l) for l in range(1,L+1)) for t in range(q)]
        nw=len(set(W)); assert nw<=L+1
        assert nw==q   # distinct values need distinct windows since 3^L>max y
        rho=p/q
        assert 3**(q-2)<=mx if q>=2 else True
        assert mx < 4*c/(2**rho-3)
        rows+=1
print("Christoffel (p,q) checked:",rows,"  integral 3x+1 cases with q>1:",c1)
# what the plain-distinctness count needs: 2^rho-3 < 36*3^-q*c ; for c=1 list q with 2^p-3^q small
for q in range(1,200):
    p=ceil(q*a)
    if 2**p==3**q: continue
    if 2**p-3**q < 3**q*(F(1)+F(12,3**q))**0 and False: pass
    r=F(2**p,3**q)  # need (2^{p/q}-3) < 36/3^q  <=>  2^p < (3+36/3^q)^q
    if F(2**p) < (3+F(36,3**q))**q: print("q=",q,"p=",p,"2^p-3^q=",2**p-3**q,"passes the size test")
