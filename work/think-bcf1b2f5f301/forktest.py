import sys
from fractions import Fraction as F
W='<repo>/work/m-b2537d3dcaf6'
sys.argv=[sys.argv[0],W]+sys.argv[1:]
sys.path.insert(0,W); sys.path.insert(0,'<repo>/work/m-b2537d3dcaf6-halfwit')
from fork import plain
from points import cell
u0,M=cell(F(-13,9),F(-40),400,120)
K,icap=int(sys.argv[2]),int(sys.argv[3])
nodes=[]; w,ex=plain((u0,M),u0,M,K+5,smax=1<<12,collect=nodes)
print("plain from start:",w,"collected",len(nodes))
na=nb=0; both=[]
for x0,s,pre in nodes[:K]:
    if x0%2==1 and s%2==0:
        a,exa=plain(((x0-1)//2,s//2),u0,M,icap)
        b,exb=plain((2*x0+1,2*s),u0,M,icap)
        na+=a is not None; nb+=b is not None
        if a is not None and b is not None: both.append((pre,a,b,str(F(s,M))))
print(f"odd nodes tested among the {K} lowest-slope tree nodes; arm (x-1)/2 closes at {na}, arm 2x+1 closes at {nb}, both at {len(both)}")
for e in both[:5]: print("  FORK",e)
