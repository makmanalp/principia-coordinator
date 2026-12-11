import sys,io,contextlib,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(10000)
from fractions import Fraction as Fr
from tree import run,v
from phys import rays
K=[]   # other rays as k-progressions (res, mod), B=10+144k
mx2=mx3=0
for idx,(sb,ss,pb,ps) in enumerate(rays):
    assert (pb-10)%144==0 and ps%144==0
    if idx==0: continue
    m=ps//144; K.append(((pb-10)//144%m,m,idx)); mx2=max(mx2,v(2,m)); mx3=max(mx3,v(3,m))
    assert m==2**v(2,m)*3**v(3,m)
print("other rays",len(K),"max v2, v3 of k-modulus",mx2,mx3)
def free(r,m,L,out=None):
    L=[(a,q,i) for (a,q,i) in L if (a-r)%__import__('math').gcd(q,m)==0]
    if not L:
        if out is not None: out.append((r,m))
        return Fr(1,m)
    if any(m%q==0 for a,q,i in L): return Fr(0)
    p=2 if any(v(2,q)>v(2,m) for a,q,i in L) else 3
    return sum(free(r+c*m,p*m,L,out) for c in range(p))
tot=free(0,1,K)
print("share of k with NO other ray (only request 0 possible):",tot,float(tot))
dmax=int(sys.argv[1])
with contextlib.redirect_stdout(io.StringIO()):
    ex,openn=run(39,576,dmax,24)
mu=Fr(0); allout=[]
for (d,a,M,j,i,word,yc,ys) in ex:
    out=[]; f=free(a,M,K,out); mu+=f; allout+=[(r,m,a,M,j,word,yc,ys) for r,m in out]
mo=sum(free(a,M,K) for a,M in openn)
print("gate-free classes to depth",dmax,":",len(ex),"; single-request AND gate-free share:",mu,float(mu),"progressions",len(allout))
print("single-request AND still open at depth",dmax,":",float(mo)," => single-request AND dropped:",float(tot-mu-mo))
allout.sort(key=lambda x:x[1])
for r,m,a,M,j,word,yc,ys in allout[:8]:
    print("  k=%d mod %d (2^%d 3^%d) inside meet class k=%d mod %d, j=%d word=%s"%(r,m,v(2,m),v(3,m),a,M,j,word))
