# Recursive splitting: try class (a mod M); on failure split M by 2 or 3 (alternating), up to depth.
import sys,json
from search3 import run,setup
b,ph,depth,maxn=map(int,sys.argv[1:5]); out=open(sys.argv[5],'a')
import io,contextlib
cov=0.0; openl=[]
def rec(a,M,d):
    global cov
    if setup(b,ph,a,M) is None: return
    with contextlib.redirect_stdout(io.StringIO()):
        h=run(b,ph,a,M,maxn,1<<20,400,out)
    if h: cov+=1/M; return
    if d==0: openl.append((a,M)); return
    p=2 if d%2==0 else 3
    for j in range(p): rec(a+M*j,M*p,d-1)
rec(0,1,depth)
print('b',b,'ph',ph,'covered fraction of phase %.4f'%cov,'open classes',len(openl),openl[:12])
