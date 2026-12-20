# World controls for the H/D dichotomy (independent of anyone's code). stdlib.
# World d: T_d(x)=x/2 or (3x+d)/2. B_d(p)=2^b p-5d shadows the cycle -5d,-7d,-10d (3|b).
# Class = set of positive integers with the same eventual cycle (all orbits tested are eventually periodic).
import math, sys
def mk(d):
    def T(x): return x//2 if x%2==0 else (3*x+d)//2
    return T
def cyc_min(T,x,cache):
    path=[]; seen={}
    while x not in cache and x not in seen:
        seen[x]=len(path); path.append(x); x=T(x)
        if len(path)>10**6: raise SystemExit("long orbit")
    if x in cache: r=cache[x]
    else: r=min(path[seen[x]:])
    for y in path: cache[y]=r
    return r
def run(d,N,bs,PMAX):
    T=mk(d); cache={}
    classes={}
    for n in range(1,N+1):
        r=cyc_min(T,n,cache)
        if r not in classes: classes[r]=n   # least member (n increasing)
    # exempt [1] and [d] (class of the fixed point d / of 1)
    ex={cyc_min(T,1,cache),cyc_min(T,abs(d),cache)} if d>0 else {cyc_min(T,1,cache)}
    rows=[]
    for r,M in sorted(classes.items()):
        if r in ex: continue
        assert M<=r
        for b in bs:
            pK=None
            for p in range(1,PMAX+1):
                x=2**b*p-5*d
                if x<=0: continue
                if cyc_min(T,x,cache)==r: pK=p; break
            rows.append((d,r,M,b,pK))
    return rows
out=[]
for d,N in ((5,20000),(13,20000),(11,20000),(7,20000)):
    rows=run(d,N,(3,6,9,12),200000)
    for (d,r,M,b,pK) in rows:
        if pK is None: astar="p_K>PMAX"
        else:
            # early at scale a  <=>  2^a * pK <= M
            astar = "late for all a>=0" if pK>M else "early iff a<=%d"%int(math.floor(math.log2(M/pK)))
        print("3x+%d class(cycle min %d) M=%d b=%d p_K=%s  -> %s"%(d,r,M,b,pK,astar))
        # exactly-one check at a=0..6: H_K(a): 2^a pK<=M ; D fails in K (a): exists p with B(p) in K and 2^a p<=M  <=> 2^a pK<=M
