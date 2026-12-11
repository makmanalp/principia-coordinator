#!/usr/bin/env python3
"""Toy-scale exact replay for think-efc1770107ae.
Price K (project: 196609), shell [2^L,2^(L+1)), class 6B-1 = 32 mod 3^R.
Checks (1) t-parametrisation of suffix starts, (2) the count inequality."""
import sys, math
from fractions import Fraction
def T(x): return x//2 if x%2==0 else (3*x+1)//2
p=math.log(2)/math.log(3); q=1-p
h=-p*math.log2(p)-q*math.log2(q); beta=-math.log2(q); s0=beta-h
def tree(C,R,L):
    """z (odd) with a path z->C of d<=L steps, exactly R odd inputs, first input odd."""
    out=[]  # (z,d)
    st=[(C,0,0)]
    while st:
        v,r,d=st.pop()
        if d>=L: continue
        if (2*v-1)%3==0:
            u=(2*v-1)//3
            if u>=1:
                if r+1==R: out.append((u,d+1))
                else: st.append((u,r+1,d+1))
        st.append((2*v,r,d+1))
    return out
def check_param(C,R,L,ts):
    W=tree(C,R,L); bad=0
    for z,d in W:
        assert 3**R*z < 2**d*C
        for t in ts:
            x=z+2**d*t; xx=x; zz=z
            for _ in range(d):
                assert xx%2==zz%2
                xx=T(xx); zz=T(zz)
            if not (zz==C and xx==C+3**R*t): bad+=1
    return len(W),bad
def run(L,R,K):
    X=2**L; cls=[]; 
    for B in range(X,2*X):
        if (6*B-1-32)%3**R==0: cls.append(B)
    acc=0; accS=0; nS=0; accS_bigy=0
    for B in cls:
        n0=4*B-1; x=n0; sparse=True
        for _ in range(L+2):
            x=T(x)
            if x<n0: sparse=False;break
        nS+=sparse
        U=9*B-1; Y=B//K
        # backward BFS up to L+1 steps, track affordable
        cur={U}; found=False; besty=None
        for i in range(1,L+2):
            nxt=set()
            for v in cur:
                nxt.add(2*v)
                if (2*v-1)%3==0: nxt.add((2*v-1)//3)
            cur=nxt
            m=min(cur)
            if m<=Y: found=True; break
        acc+=found; accS+= (found and sparse)
    # bound
    Ymax=(2**(L+1))//K; m=Ymax.bit_length()  # 2^m > Ymax
    tot=0.0; S={}
    for C,gnum,psi in ((32,6,2/3),(97,18,2/9)):
        g=K*gnum/C*(1-1/(6*X))
        W=tree(C,R,L); SR=sum(z**(-beta) for z,d in W); S[C]=(len(W),SR,min([z for z,d in W],default=None))
        Gf=(g*math.exp(-1/3))**(-s0)
        late=sum(2**(h*(n-L)) for n in range(m+1,L+1))
        tot+= C**h*Gf*SR*((m+1)*2**(h*(m-L))*psi**(-s0)*1.01+late)
    bound=2**(h*L)*3**(-h*R)*tot
    print(f"L={L} R={R} K={K}: class={len(cls)} sparse={nS} acc={acc} acc&sparse={accS} bound={bound:.2f} tree={S}")
if __name__=="__main__":
    print("h",h,"beta",beta,"s0",s0)
    for C in (32,97):
        for R in (2,4,6): print("param",C,R,check_param(C,R,26,[0,1,7,12345]))
    for (L,R,K) in [(16,2,32),(18,2,64),(18,3,64),(20,3,32),(20,4,128),(22,5,64)]:
        run(L,R,K)
