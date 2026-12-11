import sys
sys.path.insert(0,'.')
from band import T, sig, inS, K
from functools import lru_cache
inSc=lru_cache(None)(inS)
sigc=lru_cache(None)(sig)
def anc(y0,mn0,J,cap):
    # backward ordinary climbs from y0; yield (vertex, depth, pathmin)
    frontier=[(y0,mn0)]; out=[(y0,0,mn0)]; seen={y0}
    for d in range(1,J+1):
        nf=[]
        for x,mn in frontier:
            for y in (2*x, (2*x-1)//3 if x%3==2 else None):
                if y is None or y in seen: continue
                if y> 9*cap*(1.5)**(J-d): continue
                seen.add(y); m2=min(mn,y); nf.append((y,m2)); out.append((y,d,m2))
        frontier=nf
    return out
def proxy(x,cap,J,I):
    best=(sig(x),None)
    y=x; mn=x
    for i in range(I+1):
        if i>0: y=T(y); mn=min(mn,y)
        if y==1: break
        for (v,d,pm) in anc(y,mn,J,cap):
            # forward gate at v=c: price c
            if v%144==10 and v<cap and v<K*pm and inSc(v):
                L=i+d+1+sigc(9*v-1)
                if L<best[0]: best=(L,('fwd',v,i,d))
            # backward gate: v=9c-1
            if (v+1)%9==0:
                c=(v+1)//9
                if c%144==10 and c<cap and c<K*pm and inSc(c):
                    L=i+d+1+sigc(c)
                    if L<best[0]: best=(L,('bwd',c,i,d))
    return best
if __name__=='__main__':
    J=int(sys.argv[1]); I=int(sys.argv[2])
    for m in map(int,sys.argv[3:]):
        a=proxy(m,K*m,J,I); b=proxy(2*m,K*m,J,I); c=proxy(2*m,2*K*m,J,I)
        print(m,'sig',sig(m),'| m cheap:',a,'| 2m cheap:',b,'| 2m band-allowed:',c,flush=True)
