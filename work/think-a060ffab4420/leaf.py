import sys,io,contextlib,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(10000)
from math import gcd
from fractions import Fraction as Fr
from tree import run,v
from phys import rays
import free2 as F
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def live(x):
    y=x
    for _ in range(x.bit_length()):
        y=T(y)
        if y<x: return False
    return True
def nodrop(r,m):
    c,s=39+576*r,576*m; nc,ns=c,s; j=0
    while s%2==0:
        c,s=(c//2,s//2) if c%2==0 else ((3*c+1)//2,3*s//2); j+=1
        if s<ns: return None
    return j,c,s
with contextlib.redirect_stdout(io.StringIO()):
    ex,_=run(39,576,6,24)
best=[]
for (d,a,M,j,i,word,yc,ys) in ex:
    out=[]; F.free(a,M,F.K,out)
    good=[(m,r) for r,m in out if nodrop(r,m)]
    sh=sum(Fr(1,m) for m,r in good)
    print("class k=%d mod %d: single-request leaves %d, with non-dropping forced prefix %d, share %.5f of k"%(a,M,len(out),len(good),float(sh)))
    good.sort(); best+=[(m,r,a,M,j,word,yc,ys) for m,r in good[:3]]
best.sort()
for m,r,a,M,j,word,yc,ys in best[:6]:
    J,c,s=nodrop(r,m)
    Lv=[t for t in range(300000) if live(4*(10+144*(r+m*t))-1)]
    print("leaf k=%d mod %d (2^%d 3^%d) in class %d mod %d j=%d word=%s y=%d+%d t' | forced steps %d end form %d+%d t ratio %.3f | live t<3e5: %d first %s"%(r,m,v(2,m),v(3,m),a,M,j,word,yc,ys,J,c,s,s/(576*m),len(Lv),Lv[:4]))
