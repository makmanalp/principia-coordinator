import sys,io,contextlib,os,time; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(10000)
from math import gcd
from fractions import Fraction as Fr
from tree import run,v
from phys import rays
K=[]
for idx,(sb,ss,pb,ps) in enumerate(rays):
    if idx==0: continue
    m=ps//144; K.append(((pb-10)//144%m,m,idx))
mx2=max(v(2,q) for a,q,i in K); mx3=max(v(3,q) for a,q,i in K)
print("other rays",len(K),"max v2,v3 of k-modulus",mx2,mx3)
nodes=0
def free(r,m,L,out):
    global nodes; nodes+=1
    L=[(a,q,i) for (a,q,i) in L if (a-r)%gcd(q,m)==0]
    if not L:
        out.append((r,m)); return Fr(1,m)
    if any(m%q==0 for a,q,i in L): return Fr(0)
    # split on 3 first (pure 3-power rays are the dense ones), then 2
    p=3 if any(v(3,q)>v(3,m) for a,q,i in L) else 2
    return sum(free(r+c*m,p*m,L,out) for c in range(p))
if __name__=='__main__':
    dmax=int(sys.argv[1])
    with contextlib.redirect_stdout(io.StringIO()):
        ex,openn=run(39,576,dmax,24)
    mu=Fr(0); allout=[]; t0=time.time()
    for (d,a,M,j,i,word,yc,ys) in ex:
        out=[]; f=free(a,M,K,out); mu+=f
        allout+=[(r,m,a,M,j,word,yc,ys) for r,m in out]
        print("meet class k=%d mod %d j=%d word=%s y=%d+%d t: single-request share inside = %s (%.4f of class), %d progressions, nodes %d, %.0fs"%(a,M,j,word,yc,ys,f,float(f*M),len(out),nodes,time.time()-t0),flush=True)
        if time.time()-t0>int(sys.argv[2]): break
    print("TOTAL single-request AND gate-free share of k:",mu,float(mu))
    allout.sort(key=lambda x:x[1])
    for r,m,a,M,j,word,yc,ys in allout[:6]:
        print("  k=%d mod %d (2^%d 3^%d) in class k=%d mod %d"%(r,m,v(2,m),v(3,m),a,M))
