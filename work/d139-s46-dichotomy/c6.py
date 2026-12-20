# Heuristic test: is M_K/p_K(b) (mean log2 over b) ~ log2 of the entrance sum over cycle points?  Worlds 3x+d.
import math
def mk(d): return lambda x: x//2 if x%2==0 else (3*x+d)//2
def cm(T,x,cache):
    path=[]; seen={}
    while x not in cache and x not in seen:
        seen[x]=len(path); path.append(x); x=T(x)
    r=cache[x] if x in cache else min(path[seen[x]:])
    for y in path: cache[y]=r
    return r
def cycle(T,r):
    c=[r]; x=T(r)
    while x!=r: c.append(x); x=T(x)
    return c
for d in (5,13,11,17,29,-1,-17):
    T=mk(d); cache={}; cls={}
    for n in range(1,30000):
        r=cm(T,n,cache); cls.setdefault(r,n)
    ex={cm(T,1,cache)} | ({cm(T,d,cache)} if d>0 else set())
    for r,M in sorted(cls.items()):
        if r in ex or r<=0: continue
        cyc=cycle(T,r); cs=set(cyc); E=0.0
        for a in cyc:
            pre=[2*a]
            if (2*a-d)%3==0 and (2*a-d)>0 and ((2*a-d)//3)%2==1: pre.append((2*a-d)//3)
            for x in pre:
                if x not in cs: E+=M/x
        logs=[]
        for b in range(3,46,3):
            for p in range(1,10**6):
                x=2**b*p-5*d
                if x>0 and cm(T,x,cache)==r: logs.append(math.log2(M/p)); break
        g=sum(logs)/len(logs)
        print("d=%4d cycmin=%6d M=%6d L=%3d  mean log2(M/p_K)=%6.2f  log2(entrance sum)=%6.2f  diff=%5.2f"%(d,r,M,len(cyc),g,math.log2(E),g-math.log2(E)))
