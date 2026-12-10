import sys
from fractions import Fraction as F
sys.path.insert(0,'.'); sys.path.insert(0,sys.argv[1])
from points import closes, cell
n,m,limit=map(int,sys.argv[2:5])
pts=[F(x) for x in sys.argv[5:]]
for u3 in pts:
    for e in (7,10,14,20,30):
        c=cell(F(-13,9),u3,n,m)
        w,exh,sz=closes(c[0],c[1],1<<e,limit)
        print(u3,"smax=2^%d"%e,"OPEN" if w is None else "closed len %d %s"%(len(w),w if len(w)<140 else w[:140]+"..."),"exh",exh,"reach",sz,flush=True)
        if w is not None or not exh: break
