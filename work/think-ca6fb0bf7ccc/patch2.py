"""Re-search the open balls of a bf.py run with larger limits. usage: patch.py e tag part nparts DEXTRA NODES CAP timecap
Writes patch_<tag>_<part>.txt : list of (index, lean subtree or None). Progress in patch_<tag>_<part>.log"""
import sys, time, heapq
sys.path.insert(0, '<repo>/work/think-48c702d2e2e0')
from lean_replay import *
e=int(sys.argv[1]); TAG=sys.argv[2]; part=int(sys.argv[3]); nparts=int(sys.argv[4]); DEX=int(sys.argv[5]); NODES=int(sys.argv[6]); CAP=int(sys.argv[7]); TCAP=float(sys.argv[8])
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
t0=time.time(); log=open('patch2_%s_%d.log'%(TAG,part),'w')
class Fail(Exception): pass
def cover(a,b,d):
    if time.time()-t0>TCAP: raise Fail()
    w=search(a,b,NODES)
    if w is not None:
        assert valid_leaf(M,rs,(a,b),w); return ('L',w)
    if d>=DEX: raise Fail()
    return ('3',)+tuple(cover(3*a,b+i*a,d+1) for i in range(3))
openc=eval(open('open_%s.txt'%TAG).read()); res=[]; ONLY=set(int(x) for x in sys.argv[9].split(','))
for idx,(a,b) in enumerate(openc):
    if idx not in ONLY: continue
    try: t=cover(a,b,0); res.append((idx,to_lean(t))); print(idx,'ok',leaves(t),round(time.time()-t0),file=log,flush=True)
    except Fail: res.append((idx,None)); print(idx,'FAIL',round(time.time()-t0),file=log,flush=True)
    open('patch2_%s_%d.txt'%(TAG,part),'w').write(repr(res))
print('done',file=log,flush=True)
