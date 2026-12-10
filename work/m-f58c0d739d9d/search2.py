# Best-first (smallest step first, then word length) bidirectional search; same graph as search.py.
import sys,time,heapq
from search_lib import nbrs,setup
def run(b,ph,maxn,capf,wl):
    A=setup(b,b,ph)
    if not A: return
    B,x,y=A; cap=capf*B[1]; t=time.time()
    seen=[{x:''},{y:''}]; hp=[[(x[1],0,x)],[(y[1],0,y)]]; hit=None
    while (hp[0] or hp[1]) and len(seen[0])+len(seen[1])<maxn and not hit:
        for side in (0,1):
            if not hp[side]: continue
            for _ in range(64):
                if not hp[side]: break
                _,_,z=heapq.heappop(hp[side]); w=seen[side][z]
                if len(w)>=wl: continue
                for l,tz in nbrs(z,B,cap):
                    if tz[0]<=0 or tz in seen[side]: continue
                    seen[side][tz]=w+l; heapq.heappush(hp[side],(tz[1],len(w)+1,tz))
                    if tz in seen[1-side]: hit=tz;break
                if hit: break
            if hit: break
    print('b',b,'phase',ph,'|',len(seen[0]),len(seen[1]),'hit' if hit else 'none','%.0fs'%(time.time()-t),flush=True)
    if hit: print('  x',x,'y',y,'B',B,'meet',hit,'\n  lower',seen[0][hit],'\n  upper',seen[1][hit],flush=True)
b=int(sys.argv[1]); 
for ph in (0,1,2): run(b,ph,int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
