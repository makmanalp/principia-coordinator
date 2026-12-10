#!/usr/bin/env python3
"""Complementary Mersenne chart: residual P(s) <-> P(9s+2), 4s+1 = 3^a u, a=h+9>=9.
Vertices are v = p*s + q (p,q rationals), s = r + 2^N t.
2-adic residue of v known mod 2^k, k = v2(p)+N.  3-adic: v == q - p/4 mod 3^(9+v3(p)).
Moves: forward T; gate G: v==10 mod 144, v<B -> 9v-1 ; R: v==89 mod 1296, (v+1)/9<B -> (v+1)/9.
Size: parent ~ p*s < B ~ theta_h * s, theta_h = 2^(h+20)/3^(h+10)  (asymptotic in u).
For each class returns the largest theta-threshold bottleneck: minimal over merge paths of max gate slope.
"""
import sys, random
from fractions import Fraction as F
def v2(fr):
    n,d=fr.numerator,fr.denominator; k=0
    if n==0: return 10**9
    while n%2==0: n//=2;k+=1
    while d%2==0: d//=2;k-=1
    return k
def v3(fr):
    n,d=fr.numerator,fr.denominator; k=0
    if n==0: return 10**9
    while n%3==0: n//=3;k+=1
    while d%3==0: d//=3;k-=1
    return k
def mod3(fr,M):  # fr mod M (M power of 3), denominators coprime to 3
    return fr.numerator*pow(fr.denominator,-1,M)%M
def explore(r,N,p0,q0,maxgates):
    """return dict state(p,q)->min bottleneck slope (max parent slope over gates used; 0 if none)"""
    out={}
    stack=[(F(p0),F(q0),F(0),0)]
    while stack:
        p,q,bn,ng=stack.pop()
        while True:
            key=(p,q)
            if key in out and out[key]<=bn: break
            out[key]=bn
            k=v2(p)+N
            if k<1: break
            val=p*r+q
            dd=val.denominator
            assert dd%2==1, (p,q,r)
            kk=min(k,8)
            val=val.numerator*pow(dd,-1,2**kk)%(2**kk)
            prec3=9+v3(p)
            if ng<maxgates:
                g=q-p/4
                if k>=4 and prec3>=2 and val%16==10 and mod3(g,9)==1:
                    stack.append((9*p,9*q-1,max(bn,p),ng+1))
                if k>=4 and prec3>=4 and val%16==9 and mod3(g,81)==89%81:
                    stack.append((p/9,(q+1)/9,max(bn,p/9),ng+1))
            if val%2==0: p,q=p/2,q/2
            else: p,q=3*p/2,(3*q+1)/2
    return out
def classify(r,N,maxgates):
    A=explore(r,N,1,0,maxgates); B=explore(r,N,9,2,maxgates)
    best=None
    for k_,b in A.items():
        if k_ in B:
            m=max(b,B[k_])
            if best is None or m<best: best=m
    return best
if __name__=="__main__":
    N=int(sys.argv[1]); samples=int(sys.argv[2]); maxg=int(sys.argv[3])
    random.seed(1)
    import math
    res=[]
    rs = range(2**N) if samples==0 else [random.getrandbits(N) for _ in range(samples)]
    tot=0; free=0; hist={}
    ex=[]
    for r in rs:
        tot+=1
        b=classify(r,N,maxg)
        if b is None: hist['none']=hist.get('none',0)+1; continue
        if b==0: free+=1; continue
        # hmax: b < 2^(h+20)/3^(h+10)
        h=-1
        while b*3**(h+11) < 2**(h+21): h+=1
        hist[h]=hist.get(h,0)+1
        if len(ex)<8: ex.append((r,str(b),h))
    print("N",N,"classes",tot,"purchase-free",free,"gated by hmax",sorted((k,v) for k,v in hist.items() if k!='none'),"none",hist.get('none',0))
    print(ex)
