#!/usr/bin/env python3
"""Generic centre coverage game. usage: game.py row h0 h1 Lmax omax slack [Emax]
row in 303,314,224; heights h0 down to h1. Exact integers; every chain replayed."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from centres import term, bottom, tree
from collections import defaultdict, deque
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def v2(x):
    v=0
    while x%2==0: x//=2; v+=1
    return v
def cls1(c):
    if c%288==244: return ('224',v2(56+72*(c//288)))
    if c%144==91: return ('303',v2(3*c-1))
    if c%288==82: return ('314',v2(46+162*(c//288)))
    return ('NOTBOTTOM',0)
def cls(a,b): return sorted({cls1(a+b*k) for k in range(96)})
def level(c):
    # ThreeSharedEndpointRank.W levels on open classes (residueMultiplier; 314 height 2 -> 16384)
    r,h=cls1(c)
    if r=='224': return 128 if (c//288)%12==9 else 81
    if r=='303': return 122 if (c//144)%8==5 else 81
    if r=='314': return 16384 if h==2 else (384 if (c//288)%4==3 else 243)
def terms(a,b):
    s=0
    while b%2==0:
        if a%2==0: a//=2; b//=2
        else: a=(3*a+1)//2; b=3*b//2
        s+=1
    return a,b,s
def replay(a,b,K=200):
    ta,tb,s=terms(a,b)
    for k in range(K):
        x=a+b*k
        for _ in range(s): x=T(x)
        assert x==ta+tb*k
    return ta,tb,s
def caller(row,h):
    """returns nu, Mod, Ba, Bb, g (grade of lower arm, for the window)"""
    if row=='303':   # 3B-1 = 2^h n
        Mod=54; nu=next(v for v in range(1,Mod,2) if (2**h*v-2)%27==0)
        return nu,Mod,(1+2**h*nu)//3,2**h*Mod//3,h-1
    if row=='314':   # 46+162H = 2^h n, B=(2+2^(h+4) n)/9
        Mod=162; nu=next(v for v in range(1,Mod,2) if (2**h*v-46)%162==0)
        return nu,Mod,(2+2**(h+4)*nu)//9,2**(h+4)*Mod//9,h
    if row=='224':   # 56+72K = 2^h n, B = 20+2^(h+2) n
        Mod=18; nu=next(v for v in range(1,Mod,2) if (2**h*v-56)%72==0)
        return nu,Mod,20+2**(h+2)*nu,2**(h+2)*Mod,h-2
def run(row,h,TREE,Lmax,omax,slack,Emax=3,capM=None):
    nu,Mod,Ba,Bb,g=caller(row,h)
    assert cls(Ba,Bb)==[(row,h)],(cls(Ba,Bb),row,h)
    X=term(Ba,Bb); Y=term(9*Ba-1,9*Bb)
    helpers=[]
    for (c0,L,o) in TREE:
        if L>Lmax or o>omax: continue
        for E in range(Emax+1):
            for A in range(max(L,5),g+1+slack+1):
                gam=A-L+2*(E+o)
                if gam<g-10 or gam>g+14: continue
                a=c0+2**A*3**E*nu; b=2**A*3**E*Mod
                if not bottom(a): continue
                ratio=b/Bb
                if capM is not None:
                    # strict price under the current W for every k (levels are k-uniform when A>=7; checked in replay)
                    lv=max(level(a+b*k) for k in range(24))
                    if not (lv*b<=capM*Bb and lv*a<capM*Ba): continue
                    if cls1(a)[0]==row and cls1(a)[1]>=h: continue
                helpers.append((ratio,c0,L,o,E,A,term(a,b),term(9*a-1,9*b),a,b))
    helpers.sort()
    par={}
    def find(x):
        par.setdefault(x,x)
        while par[x]!=x:
            par[x]=par[par[x]]; x=par[x]
        return x
    adj=defaultdict(list)
    for hh in helpers:
        adj[hh[6]].append((hh[7],hh)); adj[hh[7]].append((hh[6],hh))
        ra,rb=find(hh[6]),find(hh[7])
        if ra!=rb: par[ra]=rb
        if find(X)==find(Y):
            prev={X:None}; dq=deque([X])
            while dq:
                u=dq.popleft()
                if u==Y: break
                for (v,h2) in adj[u]:
                    if v not in prev: prev[v]=(u,h2); dq.append(v)
            path=[]; u=Y
            while prev[u]: path.append(prev[u][1]); u=prev[u][0]
            return hh[0],path[::-1],len(helpers),(nu,Mod,Ba,Bb)
    return None,None,len(helpers),(nu,Mod,Ba,Bb)
if __name__=="__main__":
    row=sys.argv[1]; h0,h1,Lmax,omax,slack=map(int,sys.argv[2:7])
    capM=int(sys.argv[7]) if len(sys.argv)>7 else None
    TREE=tree(Lmax,omax)
    for h in range(h0,h1-1,-1):
        r,path,nh,(nu,Mod,Ba,Bb)=run(row,h,TREE,Lmax,omax,slack,capM=capM)
        if r is None: print(f"row {row} height {h}: OPEN ({nh} helpers; n={nu}+{Mod}k)",flush=True); continue
        print(f"row {row} height {h}: CLOSED, max ratio {r:.1f}, {len(path)} helpers; n={nu}+{Mod}k, B={Ba}+{Bb}k")
        print(f"   B: T^%d(B)=%d+%dk ; T^%d(9B-1)=%d+%dk"%(replay(Ba,Bb)[2],*replay(Ba,Bb)[:2],replay(9*Ba-1,9*Bb)[2],*replay(9*Ba-1,9*Bb)[:2]))
        for (ratio,c0,L,o,E,A,lo,up,a,b) in path:
            l=replay(a,b); u=replay(9*a-1,9*b)
            lv=sorted({level(a+b*k) for k in range(96)})
            print(f"   c={a}+{b}k (c0={c0},A={A},E={E}) class={cls(a,b)} levels={lv} ratio={ratio:.2f}: T^{l[2]}(c)={l[0]}+{l[1]}k ; T^{u[2]}(9c-1)={u[0]}+{u[1]}k",flush=True)
