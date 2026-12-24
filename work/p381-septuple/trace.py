import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sys
from search import B, channels, X
sys.setrecursionlimit(10000)

def longest(P, cap, memo):
    key=(P,cap)
    if key in memo: return memo[key]
    best=[]
    for q,Pn in channels(P,cap):
        path=[(q,Pn)]+longest(Pn,q,memo)
        if len(path)>len(best): best=path
    memo[key]=best
    return best

k=int(sys.argv[1]); s0min=int(sys.argv[2]) if len(sys.argv)>2 else 35
b=B(k)
for q,P in channels(b,10**9):
    if q-k<s0min: continue
    path=[(q,P)]+longest(P,q,{})
    n=k
    out=[]
    for j,(qq,PP) in enumerate(path):
        s=qq-n
        # value after removal is P(n-1,C'); C' = (3^n X - PP)/2^(n-1)
        nn=n-1
        num=3**(nn+1)*X-PP
        Cp = num/2**nn
        out.append(f"q={qq}(s={s}) P'={PP} C'={Cp:.6g}")
        n-=1
    print(f"s0={q-k} depth={len(path)} end P={path[-1][1]}")
    for o in out: print("   ",o)
