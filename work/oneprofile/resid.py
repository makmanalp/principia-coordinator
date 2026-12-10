# For parent B=10+144k: does the one-family certificate itself, with gates restricted to c in A, c<B
# (what Below_V(B) supplies at a (2;1,4) parent), bring u=B/2 and v=(81u-1)/4 down to 1?
import sys
from math import gcd
rows=[l.split() for l in open(sys.argv[1])]
rows=[(int(r),int(h),w) for r,h,w in rows]
from collections import defaultdict
bymod=defaultdict(dict)
for r,h,w in rows: bymod[h][r]=w
mods=sorted(bymod)
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def step(x,B):
    """return (smaller y, ok) ; ok False if a needed gate has c>=B"""
    if x%2==0: return x//2,True
    if x%4==1: return T(T(x)),True
    k=(x-3)//4
    for h in mods:
        w=bymod[h].get(k%h)
        if w is not None: break
    else: raise SystemExit('uncovered')
    r=k%h
    if k==r:  # base j=0: plain orbit
        return 1,True
    y=x; ok=True
    for ch in w:
        if ch=='H': y//=2
        elif ch=='D': y*=2
        elif ch=='O': y=(3*y+1)//2
        elif ch=='I': y=(2*y-1)//3
        elif ch=='A': y=4*y+1
        elif ch=='J': y=(y-1)//4
        elif ch=='G':
            if y>=B: ok=False
            y=9*y-1
        elif ch=='R':
            y=(y+1)//9
            if y>=B: ok=False
    assert y<x
    return y,ok
def served(x,B):
    while x>1:
        x,ok=step(x,B)
        if not ok: return False
    return True
lo,hi=int(sys.argv[2]),int(sys.argv[3])
fail=0;fu=0;fv=0;ex=[]
for k in range(lo,hi):
    B=10+144*k;u=B//2;v=(81*u-1)//4
    su=served(u,B);sv=served(v,B)
    fu+=not su;fv+=not sv
    if not(su and sv):
        fail+=1
        if len(ex)<6: ex.append((k,B,su,sv))
print('k in [%d,%d): open at rank V (cert + same-row gates below B only): %d (%.4f); u fails %d, v fails %d'%(lo,hi,fail,fail/(hi-lo),fu,fv)); print(ex)
