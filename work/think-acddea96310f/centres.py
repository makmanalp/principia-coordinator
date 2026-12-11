#!/usr/bin/env python3
"""Coverage game over helper centres for row 303 height a=g+1 (two-grade link g <-> g+2).
Forms alpha+beta*k with n = nu+54k. Exact integers."""
import sys
from collections import defaultdict
def term(a,b):
    while b%2==0:
        if a%2==0: a//=2; b//=2
        else: a=(3*a+1)//2; b=3*b//2
    return (a,b)
def bottom(a):
    return a%288==244 or a%144==91 or a%288==82
def row(a):
    if a%288==244:
        x=56+72*(a//288); r='224'
    elif a%144==91:
        x=3*a-1; r='303'
    else:
        x=46+162*(a//288); r='314'
    return r
def tree(Lmax,omax):
    # all c0 with path to 1 of length L, o odd steps (first hit of 1)
    out=[]; lvl=[(1,0)]
    for L in range(1,Lmax+1):
        nx=[]
        for (x,o) in lvl:
            y=2*x
            nx.append((y,o))
            if (2*x-1)%3==0:
                z=(2*x-1)//3
                if z>1 and o<omax: nx.append((z,o+1))
        nx=[(x,o) for (x,o) in nx if x!=1]
        for (x,o) in nx: out.append((x,L,o))
        lvl=nx
    return out
def run(g,Lmax,omax,slack,Emax=3,verbose=True):
    inv=pow(2,-(g+1),27); nu=(2*inv)%27
    if nu%2==0: nu+=27
    X=term(1+2**g*nu,2**g*54); Y=term(1+2**(g+2)*nu,2**(g+2)*54)
    helpers=[]
    for (c0,L,o) in TREE:
        if L>Lmax or o>omax: continue
        for E in range(Emax+1):
            for A in range(max(L,4),g+1+slack+1):
                gam=A-L+2*(E+o)
                if gam<g-8 or gam>g+12: continue
                a=c0+2**A*3**E*nu; b=2**A*3**E*54
                if not bottom(a): continue
                # ratio c/B = 3^(E+1)*2^(A-g-1)
                ratio=3**(E+1)*2.0**(A-g-1)
                lo=term(a,b); up=term(9*a-1,9*b)
                helpers.append((ratio,c0,L,o,E,A,lo,up))
    helpers.sort()
    par={}
    def find(x):
        par.setdefault(x,x)
        while par[x]!=x:
            par[x]=par[par[x]]; x=par[x]
        return x
    adj=defaultdict(list)
    for h in helpers:
        adj[h[6]].append((h[7],h)); adj[h[7]].append((h[6],h))
        ra,rb=find(h[6]),find(h[7])
        if ra!=rb: par[ra]=rb
        if find(X)==find(Y):
            # BFS path using helpers up to this ratio
            from collections import deque
            prev={X:None}; dq=deque([X])
            while dq:
                u=dq.popleft()
                if u==Y: break
                for (v,hh) in adj[u]:
                    if v not in prev: prev[v]=(u,hh); dq.append(v)
            path=[]; u=Y
            while prev[u]: path.append(prev[u][1]); u=prev[u][0]
            return h[0],path[::-1],len(helpers),nu
    return None,None,len(helpers),nu
if __name__=="__main__":
    g0,g1,Lmax,omax,slack=map(int,sys.argv[1:6])
    TREE=tree(Lmax,omax)
    print("tree",len(TREE),file=sys.stderr)
    for g in range(g0,g1-1,-1):
        r,path,nh,nu=run(g,Lmax,omax,slack)
        if r is None: print(f"g={g} (303 height {g+1}) nu={nu}: OPEN with {nh} helpers"); continue
        print(f"g={g} (303 height {g+1}) nu={nu}: CLOSED max ratio {r:.1f}, {len(path)} helpers of {nh}")
        for (ratio,c0,L,o,E,A,lo,up) in path:
            a=c0+2**A*3**E*nu
            print(f"   c0={c0} L={L} o={o} E={E} A={A} ratio={ratio:.1f} row={row(a)} c={a}+{2**A*3**E*54}k")
