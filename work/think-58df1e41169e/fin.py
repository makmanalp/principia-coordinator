import sys; sys.path.insert(0,"/private/tmp/claude-501/s/990722999094/scratchpad/pillock")
from fractions import Fraction as Fr
from collections import deque
from g import *
from mixed_fn import cell
def bfs(a,s,ms,cap):
    Ab,Sb=2*a,2*s; x0=(a,s); seen={x0:""}; q=deque([x0])
    while q and len(seen)<cap:
        x=q.popleft()
        if fin(x,Ab,Sb): return seen[x],len(seen),True
        for op in range(6):
            y=step(x,op,Ab,Sb)
            if y is None or y in seen or y[1]>ms*s: continue
            seen[y]=seen[x]+L[op]; q.append(y)
    return None,len(seen),len(seen)<cap
a,s=cell(Fr(-13,9),-103,40,16)
for ms in (64,128,256,512,1024):
    w,nn,ex=bfs(a,s,ms,3*10**6)
    print("mixed candidate n=40 m=16 maxslope",ms,"shortest word:",(w if w is None else (len(w),w[:160])),"states",nn,"exhausted",ex,flush=True)
# depth-10 census with larger excursion
n=10; s=144<<n
for ms,cap in ((64,4000),(1024,20000)):
    op=0
    for j in range(1<<n):
        w,nn,ex=bfs(59+144*j,s,ms,cap)
        if w is None: op+=1
    print("depth 10 plain-word census maxslope",ms,"cap",cap,"open",op,"of 1024",flush=True)
