# Sub-phase search: k = r_b + 3^b*ph + 3^(b+1)*(a + M*i); prints hits compactly and stores them as JSON lines.
import sys,time,heapq,json
from search_lib import nbrs
def setup(b,ph,a,M):
    m=3**b; r=(-1635*pow(2048,-1,m))%m
    k=(r+m*ph+3*m*a,3*m*M)
    if ((1635+2048*k[0])//m)%3==0: return None
    Q=((1635+2048*k[0])//m, 2048*k[1]//m)
    return k,(4*(115+144*k[0]),576*k[1]),(2**b*Q[0]-1,2**b*Q[1]),(4*2**b*Q[0]-1,4*2**b*Q[1])
def run(b,ph,a,M,maxn,capf,wl,out):
    A=setup(b,ph,a,M)
    if not A: return None
    k,B,x,y=A; cap=capf*B[1]; t=time.time()
    seen=[{x:''},{y:''}]; hp=[[(x[1],0,x)],[(y[1],0,y)]]; hit=None
    while hp[0] and hp[1] and len(seen[0])+len(seen[1])<maxn and not hit:
        for side in (0,1):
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
    print('b',b,'ph',ph,'a',a,'M',M,'|',len(seen[0]),len(seen[1]),'HIT %d+%d'%(len(seen[0][hit]),len(seen[1][hit])) if hit else 'none','%.0fs'%(time.time()-t),flush=True)
    if hit: out.write(json.dumps({'b':b,'k':k,'B':B,'x':x,'y':y,'meet':hit,'lower':seen[0][hit],'upper':seen[1][hit]})+'\n'); out.flush()
    return bool(hit)
if __name__=='__main__':
    b,ph,M,maxn=map(int,sys.argv[1:5])
    out=open(sys.argv[5],'a')
    for a in range(M): run(b,ph,a,M,maxn,1<<20,400,out)
