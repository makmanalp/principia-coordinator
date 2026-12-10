#!/usr/bin/env python3
"""Germ price table at the mixed point (v -> -1 in Z_2, u -> u0 in Z_3) for callback rows.
Exact integers / Fractions only. Usage: python3 -I germ.py [cap_log2] """
import sys
from fractions import Fraction as F
BANNED=[(9216,4672),(4608,2368),(4608,3520),
 (4,1),(8192,2031),(262144,194543),(4782969,1),(4782969,4782952),(1099511627776,1099511627759),
 (1099511627776,1099511627768),(1099511627776,1099511627775),(1099511627776,0),(72,55),(128,0),
 (16,9),(16,3),(32,6),(32,2),(64,4),(64,44),(128,88),(128,72),(256,144),(256,48),(512,96),(512,32),
 (1024,64),(1024,704),(1024,192)]
ROWS=[((2,1,4),5),((2,1,3),95),((2,2,4),61),((2,3,5),71),((3,0,3),91),((3,1,3),59)]
K2=60; M2=1<<K2          # 2-adic precision
TP=16                    # ternary precision of u at the point (u = u0 mod 3^16), as in n-ddc710db51
def split(m):
    a=0
    while m%2==0: m//=2; a+=1
    return a,m
def classes(c2,c3,p3):
    """banned classes hit by c, given c mod 2^K2 and c mod 3^p3 (None = undecided at this precision)"""
    hit=[]
    for (m,r) in BANNED:
        a,t=split(m)
        ok2 = (c2 - r) % (1<<a) == 0
        if t==1: ok3=True
        else:
            b=0; tt=t
            while tt>1: tt//=3; b+=1
            if b>p3: ok3=None
            else: ok3 = (c3 - r) % t == 0
        if ok2 and ok3: hit.append((m,r))
        elif ok2 and ok3 is None: hit.append((m,r,'?'))
    return hit
def row(g,d,D,u0,cap):
    v0=(3**D*u0-1)//(1<<g); assert 3**D*u0==1+(1<<g)*v0 and v0%2==1 and ((1<<d)*u0)%9==1
    su=9<<(g+1); sv=9*3**D*2; B0=(1<<d)*u0; sB=(1<<d)*su
    # 2-adic point: v=-1.  3-adic point: v = v0 (k=0), precision of v: 3^(TP+D)
    p3v=TP+D
    out=[]; seen=set()
    # node: value x = (A*v + Bt)/Q as exact rational affine in v ; keep (num_a, num_b, den) with x=(na*v+nb)/den
    stack=[((1,0,1),"",0)]
    while stack:
        (na,nb,den),w,nI=stack.pop()
        if (na,nb,den) in seen: continue
        seen.add((na,nb,den))
        xN=F(na*v0+nb,den); assert xN.denominator==1; xN=int(xN)
        x2=((-na+nb)*pow(den,-1,M2))%M2
        prec=p3v-nI                       # ternary digits of x still fixed at the point
        slope=F(na*sv,den)                # x = xN + slope*k on the row progression (if integral)
        rho=F(na,den)*F(3**D,(1<<(g+d)))  # limit of x/B
        # gates
        if prec>=2 and xN%9==1:
            c2=x2; out.append(("G",w,rho,xN,classes(c2,xN,prec),slope.denominator==1))
        if prec>=4 and xN%81==8:
            cN=(xN+1)//9; c2=((x2+1)*pow(9,-1,M2))%M2
            out.append(("R",w,rho/9,cN,classes(c2,cN,prec-2),slope.denominator==1))
        # children
        if rho*2<=F(2)**cap: stack.append(((2*na,2*nb,den),w+"D",nI))
        if prec>=5 and xN%3==2: stack.append(((2*na,2*nb-den,3*den),w+"I",nI+1))
    return dict(g=g,d=d,D=D,u0=u0,v0=v0,su=su,sv=sv,B0=B0,sB=sB,gates=out,nodes=len(seen))
def uorbit(g,D):
    x=F(1-(1<<g),3**D); o=[x]
    for _ in range(60):
        x = x/2 if x.numerator%2==0 else (3*x+1)/2
        o.append(x)
        if x==1: break
    return o
if __name__=="__main__":
    cap=int(sys.argv[1]) if len(sys.argv)>1 else 8
    for (g,d,D),u0 in ROWS:
        r=row(g,d,D,u0,cap)
        C=F(38*3**D,1<<(d+g))
        print(f"\nROW ({g};{d},{D}) u={u0}+{r['su']}k B={r['B0']}+{r['sB']}k v={r['v0']}+{r['sv']}k  k*=-{F(r['v0']+1,r['sv'])} (2-adic)  descent=(3/2)^s*{float(C):.2f}  nodes={r['nodes']}")
        o=uorbit(g,D); print("  u-side at point:", " -> ".join(str(x) for x in o[:14]), "(len %d)"%len(o))
        gs=sorted(r['gates'],key=lambda t:t[2])
        for kind,w,rho,cN,hit,integral in gs[:int(sys.argv[2]) if len(sys.argv)>2 else 8]:
            print(f"  {kind} price c/B={float(rho):9.4f} ({rho})  word={w or '-'}  c@k=0: {cN}  {'FREE' if not hit else 'charged '+str(hit[:2])} {'whole-row' if integral else 'ternary-refined'}")
        fr=[t for t in gs if not t[4] and t[2]<1]; ch=[t for t in gs if t[2]*152<1]
        print("  free gates with c<B:",len(fr),"| any gates with 152c<B:",len(ch),"| gates listed:",len(gs))
