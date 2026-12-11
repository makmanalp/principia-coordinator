#!/usr/bin/env python3
"""Split coverage game at ThreeCompanionSevenRank (Dumdum2). Exact integers.
usage: split.py row h s R budget [samelevel=1]
Caller: row/height class, cofactor split k = r + 2^s k'. A leaf closes when term(B) and term(9B-1)
are joined by gates Q(c), c = alpha+beta*k' uniformly in a Cheap7 class:
  - class != caller class: any size up to 2^R * caller (legal after one more K-lift of the caller class)
  - class == caller class: only if 2*alpha <= Ba and 2*beta <= Bb (uniformly smaller; legal at any rank of this shape)
Helpers are generated from the backward tree (E: x->2x, O: x->(2x-1)/3) of each reached terminal form."""
import sys
from math import gcd
from collections import deque
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def v2(x):
    v=0
    while x%2==0: x//=2; v+=1
    return v
def uv2(p,q):
    if p<=0: return None
    v=v2(p)
    if q==0 or v2(q)>v: return v
    return None
def term(a,b):
    while b%2==0:
        if a%2==0: a//=2; b//=2
        else: a=(3*a+1)//2; b=3*b//2
    return (a,b)
def classify(al,be):
    if al<=0: return None
    if be%288==0:
        H0=al//288; Hq=be//288
        if al%288==244:
            v=uv2(56+72*H0,72*Hq)
            if v is not None and v<8: return ('224',v)
            return None
        if al%288==82:
            own=uv2(46+162*H0,162*Hq); comp=uv2(56+216*H0,216*Hq); sd=uv2(3*al-278,3*be)
            if None not in (own,comp,sd) and own<6 and comp<7 and sd<22: return ('314',own,comp)
            return None
    if be%144==0 and al%144==91:
        v=uv2(3*al-1,3*be)
        if v is None or v>=7: return None
        if v==4:
            g=gcd(be,1024)
            if al%g==795%g: return None
        return ('303',v)
    return None
def caller(row,h):
    if row=='303':
        Mod=54; nu=next(v for v in range(1,Mod,2) if (2**h*v-2)%27==0)
        return (1+2**h*nu)//3,2**h*Mod//3
    if row=='224':
        Mod=18; nu=next(v for v in range(1,Mod,2) if (2**h*v-56)%72==0)
        return 20+2**(h+2)*nu,2**(h+2)*Mod
    if row=='314':
        Mod=162; nu=next(v for v in range(1,Mod,2) if (2**h*v-46)%162==0)
        return (2+2**(h+4)*nu)//9,2**(h+4)*Mod//9
def edges(F,Ba,Bb,ccls,R,same):
    """yield (other terminal, helper c, side) ; side 'L' means F is on c's orbit, 'U' on 9c-1's"""
    maxb=Bb<<R
    st=[F]
    while st:
        a,b=st.pop()
        if b%2==0:
            for side,(al,be) in (('L',(a,b)),('U',((a+1)//9,b//9) if (a%9==8 and b%9==0) else (0,0))):
                cl=classify(al,be) if al>0 else None
                if cl is None: continue
                if cl[:2]==ccls[:2] or (cl[0]==ccls[0]=='314'):
                    if not (same and 2*al<=Ba and 2*be<=Bb): continue
                yield (term(9*al-1,9*be) if side=='L' else term(al,be)),(al,be),side,cl
        if 2*b<=maxb:
            st.append((2*a,2*b))
            if b%3==0 and a%3==2: st.append(((2*a-1)//3,2*b//3))
def solve(Ba,Bb,ccls,R,budget,same=True):
    X=term(Ba,Bb); Y=term(9*Ba-1,9*Bb)
    if X==Y: return [],0
    par={X:None,Y:None}; side={X:0,Y:1}
    dq=[deque([X]),deque([Y])]; n=0
    while dq[0] or dq[1]:
        for s in (0,1):
            if not dq[s]: continue
            F=dq[s].popleft(); n+=1
            if n>budget: return None,n
            for (G,c,sd,cl) in edges(F,Ba,Bb,ccls,R,same):
                if G in side:
                    if side[G]!=s:
                        # path
                        p=[(F,c,sd,cl,G)]
                        u=F
                        while par[u]: p.append(par[u]); u=par[u][0] if False else par[u][-1]
                        u=G
                        while par[u]: p.append(par[u]); u=par[u][-1]
                        return p,n
                    continue
                side[G]=s; par[G]=(G,c,sd,cl,F); dq[s].append(G)
    return None,-n
def reach(x,y,cap=3000):
    for _ in range(cap):
        if x==y: return True
        x=T(x)
    return False
def verify(path,KK=60):
    for (F,c,sd,cl,G) in path:
        for k in range(KK):
            cv=c[0]+c[1]*k; f=F[0]+F[1]*k; g=G[0]+G[1]*k
            lo,up=(f,g) if sd=='L' else (g,f)
            # which terminal is on which arm depends on orientation of stored tuple; accept either
            ok=(reach(cv,f) and reach(9*cv-1,g)) or (reach(cv,g) and reach(9*cv-1,f))
            assert ok,(F,c,sd,G,k)
            assert cv%9==1
if __name__=="__main__":
    import signal; signal.alarm(900)
    row=sys.argv[1]; h,s,R,budget=map(int,sys.argv[2:6]); same=(len(sys.argv)<7 or sys.argv[6]=='1')
    Ba,Bb=caller(row,h)
    ccls=classify(Ba+Bb, 2*Bb*144) or (row,h)
    closed=0; openl=[]
    for r in range(2**s):
        a,b=Ba+Bb*r,Bb*2**s
        p,n=solve(a,b,(row,h),R,budget,same)
        if p is None:
            openl.append(r); print(f"leaf r={r}: OPEN (nodes {n})",flush=True)
        else:
            verify(p); closed+=1
            print(f"leaf r={r}: CLOSED {len(p)} gates (nodes {n}) maxratio 2^{max((c[1]/b) for (_,c,_,_,_) in p).bit_length() if False else ''}"+" ".join(f"{cl}{'<' if c[1]<b else '>'}" for (_,c,_,cl,_) in p),flush=True)
    print(f"SCORE row {row} h {h} split {s}: {closed}/{2**s} closed; open residues {openl}",flush=True)
