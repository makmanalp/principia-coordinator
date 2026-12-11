"""As blind.py, plus a general fallback BFS (moves A,B,a,b,J,k and the paid macros) when the blind search fails."""
import sys, time, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import deque
from lean_replay import *
E=int(sys.argv[1]); LMAX=int(sys.argv[2]); DMAX=int(sys.argv[3]); CAP=int(sys.argv[4]); NODES=int(sys.argv[5])
M=int(sys.argv[6]); rs=[int(sys.argv[7])]; TAG=sys.argv[8]
ell2='ba'*(E-1)+'j'+'A'*(2*E-2)
ell1='a'+ell2+'A'
def desc(x0,y): return 2<=y[1] and y[0]<=x0[0] and y[1]<x0[1]
def forward_ok(x0,y):
    suf=''
    for _ in range(400):
        if desc(x0,y): return suf
        if y[0]%2: return None
        m='A' if y[1]%2 else 'B'
        z=nxt(m,y)
        if not permitted(M,rs,m,y,z): return None
        y=z; suf+=m
    return None
def blind(a,b,lmax):
    x0=(a,b)
    for pre in ('','B','BB'):
        x=replay(M,rs,x0,pre)
        if x is None: continue
        frontier=[(x,pre)]
        for depth in range(lmax+1):
            nf=[]
            for (y,w) in frontier:
                for mac in (ell2,ell1):
                    z=replay(M,rs,y,mac)
                    if z is not None:
                        suf=forward_ok(x0,z)
                        if suf is not None: return w+mac+suf
                suf=forward_ok(x0,y) if depth>0 else None
                if suf is not None: return w+suf
                nf.append((nxt('a',y),w+'a'))
                if y[0]%3==0 and y[1]%3==0 and y[1]>0: nf.append((nxt('b',y),w+'b'))
            frontier=nf
            if len(frontier)>20000: break
    return None
MOVES=['A','B','a','b','J','k',ell2,ell1]
def general(a,b):
    x0=(a,b); seen={x0}; dq=deque([(x0,'')]); n=0
    while dq and n<NODES:
        y,w=dq.popleft(); n+=1
        for mv in MOVES:
            z=replay(M,rs,y,mv)
            if z is None or z in seen: continue
            if z[0]>CAP*a: continue
            if desc(x0,z): return w+mv
            seen.add(z); dq.append((z,w+mv))
    return None
stats={'leaves':0,'fail':0,'maxd':0,'maxw':0,'general':0}
def cover(a,b,d):
    w=blind(a,b,LMAX)
    if w is None and d>=4:
        w=general(a,b)
        if w is not None: stats['general']+=1
    if w is not None:
        assert valid_leaf(M,rs,(a,b),w)
        stats['leaves']+=1; stats['maxd']=max(stats['maxd'],d); stats['maxw']=max(stats['maxw'],len(w))
        return ('L',w)
    if d>=DMAX:
        stats['fail']+=1; print('FAIL',a,b,file=sys.stderr); return ('L','?')
    return ('3',)+tuple(cover(3*a,b+i*a,d+1) for i in range(3))
t0=time.time()
X=cover(4,4,0)
tree=('2',('L','A'),('2',X,('L','BA')))
ok = stats['fail']==0 and valid_tree(M,rs,tree,1,3)
print('E',E,'M',M,'valid',ok,'leaves',leaves(tree),stats,'sec',round(time.time()-t0,1))
if ok: open('cert_%s.txt'%TAG,'w').write(to_lean(tree))
