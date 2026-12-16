#!/usr/bin/env python3
"""Stdlib reference (Sorbet115) for anton's matching question (n-872042f921). Exact integers.
R_q(y)=(3y+q*2^v2(y))/4 (n-07f06e2caa; same as work/anton-mod16/ref.py). F_q(u)=1 iff the orbit of odd u reaches a power of two before a half-integer
(orbits unresolved after 4000 steps count 0).  usage: ref.py q lgX
Prints, for several families, nB nD matched deficit  -- to be compared with ./fast q lgX ...
Plain/drop/res/filt families: exact greedy; hk families: Kuhn augmenting paths (independent of the C code's greedy+HK)."""
import sys
def F(u,q):
    y=u
    for _ in range(4000):
        v=(y&-y).bit_length()-1
        if (y>>v)==1: return 1
        z=3*y+q*(1<<v)
        if z&3: return 0
        y=z//4
        if y>(1<<58): return 0
    return 0
def build(q,N):
    S=[u for u in range(1,N+1,2) if F(u,q)]
    D=[(c,d,c*d) for c in S for d in S if c*d<=N]
    B=[(a,b,a*b) for a in range(1,N+1,2) for b in range(1,N//a+1,2) if 3*a<=4*b and 3*b<=4*a]
    D.sort(key=lambda t:(t[2],t[0],t[1])); B.sort(key=lambda t:(t[2],t[0],t[1])); return B,D
def greedy(B,D,num=0,den=1,key=lambda x,y:0,dfilter=lambda c,d:True):
    from collections import defaultdict
    gb=defaultdict(list); gd=defaultdict(list)
    for t in B: gb[key(t[0],t[1])].append(t)
    for t in D:
        if dfilter(t[0],t[1]): gd[key(t[0],t[1])].append(t)
    matched=0
    for k,bl in gb.items():
        dl=gd.get(k,[]); ptr=0; lo=0
        for (a,b,p) in bl:
            if num:
                while lo<len(dl) and dl[lo][2]*den<p*num: lo+=1
            ptr=max(ptr,lo)
            if ptr<len(dl) and dl[ptr][2]<=p: matched+=1; ptr+=1
    return matched
def kuhn(B,D,pred):
    sys.setrecursionlimit(100000)
    adj=[[j for j,(c,d,pd) in enumerate(D) if pd<=p and pred(a,b,c,d)] for (a,b,p) in B]
    mD=[-1]*len(D)
    def aug(u,seen):
        for v in adj[u]:
            if v in seen: continue
            seen.add(v)
            if mD[v]<0 or aug(mD[v],seen): mD[v]=u; return True
        return False
    return sum(aug(u,set()) for u in range(len(B)))
if __name__=="__main__":
    q=int(sys.argv[1]); lg=int(sys.argv[2]); N=1<<lg; B,D=build(q,N)
    print(f"q={q} X={N} nB={len(B)} nD={len(D)}")
    r=lambda name,m: print(f"  {name}: matched={m} deficit={len(B)-m}")
    r("plain",greedy(B,D))
    r("drop 100/101",greedy(B,D,100,101)); r("drop 1/1",greedy(B,D,1,1)); r("drop 1/2",greedy(B,D,1,2))
    for m in (3,9): r(f"res kind0 m={m}",greedy(B,D,key=lambda x,y,m=m:(x%m,y%m)))
    r("res kind1 m=3",greedy(B,D,key=lambda x,y:x%3))
    r("res kind3 m=9",greedy(B,D,key=lambda x,y:tuple(sorted((x%9,y%9)))))
    r("filt rho=2",greedy(B,D,dfilter=lambda c,d:c<=2*d and d<=2*c))
    r("cap 600",greedy(B,D,dfilter=lambda c,d:c<=600 and d<=600))
    if lg<=12:
        r("hk dom lam=1",kuhn(B,D,lambda a,b,c,d:c<=a and d<=b))
        r("hk dom lam=2",kuhn(B,D,lambda a,b,c,d:c<=2*a and d<=2*b))
        r("hk mult lam=2",kuhn(B,D,lambda a,b,c,d:c<=2*a and 2*c>=a and d<=2*b and 2*d>=b))
        r("hk keep",kuhn(B,D,lambda a,b,c,d:c==a or d==b))
        r("hk keepany",kuhn(B,D,lambda a,b,c,d:c==a or d==b or c==b or d==a))
        r("hk dom-swap lam=2",kuhn(B,D,lambda a,b,c,d:(c<=2*a and d<=2*b) or (c<=2*b and d<=2*a)))
        r("hk maxout lam=2",kuhn(B,D,lambda a,b,c,d:max(c,d)<=2*max(a,b)))
