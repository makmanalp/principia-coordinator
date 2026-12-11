import sys, itertools
import mirror
from mirror import *
from math import log2
row=int(sys.argv[1]); lo=int(sys.argv[2]); hi=int(sys.argv[3]); slack=float(sys.argv[4]) if len(sys.argv)>4 else 8
D=ROWS[row][0]
for a in range(hi,lo-1,-1):
    res=[]
    for arm in ("lower","upper"):
        start=(a,0,D) if arm=="lower" else (a,2,9*D+1)
        mirror.NINECAP=a+log2(ROWS[row][1])-KUNI-0.001
        g=thr(row,a)
        best,path,n=search(start,g,L(start)+slack,maxnodes=int(sys.argv[5]) if len(sys.argv)>5 else 200000)
        w=''.join(m for m,_ in path)
        res.append((best[0]<=g, round(g-best[0],3), ' '.join(f"{k}{len(list(v))}" for k,v in itertools.groupby(w)), n))
    print(a,res,flush=True)
