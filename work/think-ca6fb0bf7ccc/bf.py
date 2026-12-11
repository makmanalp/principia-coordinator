"""Best-first leaf search for M_e certificates (x = n+1 coordinates, Lean validTree semantics via lean_replay).
usage: bf.py e DMAX NODES CAP tag [timecap_s]
Tree top as in n-80b95ab8ed: two(A, two(X, BA)); X splits x = 0 mod 4 by 3 only.
Progress lines go to bf_<tag>.log."""
import sys, time, os, heapq
sys.path.insert(0, '<repo>/work/think-48c702d2e2e0')
from lean_replay import *
e=int(sys.argv[1]); DMAX=int(sys.argv[2]); NODES=int(sys.argv[3]); CAP=int(sys.argv[4]); TAG=sys.argv[5]
TCAP=float(sys.argv[6]) if len(sys.argv)>6 else 1500
E=e+1; M=4**E; rs=[2*4**e+1]
ell2='ba'*(E-1)+'j'+'A'*(2*E-2); ell1='a'+ell2+'A'
MOVES=['A','B','a','b','J','k',ell2,ell1]
def desc(x0,y): return 2<=y[1] and y[0]<=x0[0] and y[1]<x0[1]
def search(a,b,nodes):
    x0=(a,b); seen={x0}; h=[(a,0,x0,'')]; n=0
    while h and n<nodes:
        _,_,y,w=heapq.heappop(h); n+=1
        for mv in MOVES:
            z=replay(M,rs,y,mv)
            if z is None or z in seen or z[0]>CAP*a: continue
            if desc(x0,z): return w+mv
            seen.add(z); heapq.heappush(h,(z[0],len(w)+len(mv),z,w+mv))
    return None
stats={'leaves':0,'fail':0,'maxd':0,'maxw':0}; bydepth={}; openc=[]
t0=time.time(); log=open('bf_%s.log'%TAG,'w')
def cover(a,b,d):
    w=search(a,b,NODES) if time.time()-t0<TCAP else None
    if w is not None:
        assert valid_leaf(M,rs,(a,b),w)
        stats['leaves']+=1; stats['maxd']=max(stats['maxd'],d); stats['maxw']=max(stats['maxw'],len(w))
        bydepth[d]=bydepth.get(d,0)+1
        if stats['leaves']%50==0: print(stats,round(time.time()-t0),file=log,flush=True)
        return ('L',w)
    if d>=DMAX or time.time()-t0>=TCAP:
        stats['fail']+=1; openc.append((a,b)); return ('L','?')
    return ('3',)+tuple(cover(3*a,b+i*a,d+1) for i in range(3))
X=cover(4,4,0)
tree=('2',('L','A'),('2',X,('L','BA')))
ok = stats['fail']==0 and valid_tree(M,rs,tree,1,3)
print('e',e,'valid',ok,'leaves',leaves(tree),stats,'bydepth',sorted(bydepth.items()),'sec',round(time.time()-t0,1),file=log,flush=True)
print('e',e,'valid',ok,'leaves',leaves(tree),stats,'bydepth',sorted(bydepth.items()),'sec',round(time.time()-t0,1))
open('tree_%s.txt'%TAG,'w').write(to_lean(tree))
open('open_%s.txt'%TAG,'w').write(repr(openc))
