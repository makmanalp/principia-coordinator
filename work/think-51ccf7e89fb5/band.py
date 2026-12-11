import sys
sys.path.insert(0,'<repo>/work/audit-R3')
from decode import load
rays=load('<repo>/work/think-51ccf7e89fb5/TMS.lean')
assert len(rays)==18822
K=196609
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def sig(x):
    k=0
    while x!=1: x=T(x); k+=1
    return k
def drops(n):
    x=n
    for i in range(n.bit_length()+1):
        if 0<x<n: return True
        x=T(x)
    return False
byP={}
for (n0,s,p0,P) in rays:
    if P>0: byP.setdefault(P,[]).append((n0,s,p0))
def inS(c):
    if c%144!=10: return False
    for P,L in byP.items():
        for (n0,s,p0) in L:
            if p0<=c and (c-p0)%P==0:
                if not drops(n0+s*((c-p0)//P)): return True
    return False
def ancestors(x0,lo,hiw,J):
    # BFS backward from x0, nodes stay > lo; yield (node, depth) in window
    out=[]; frontier=[(x0,x0)]; seen={x0}
    for d in range(1,J+1):
        nf=[]
        for x,mn in frontier:
            for y in (2*x, (2*x-1)//3 if x%3==2 else None):
                if y is None or y<=lo or y in seen: continue
                if y> hiw*(3/2)**(J-d): continue
                seen.add(y); nf.append((y,min(mn,y)))
                if K*lo<=y<hiw and y%144==10 and y<K*mn: out.append((y,d))
        frontier=nf
    return out
if __name__=='__main__':
    J=int(sys.argv[1]); ms=[int(a) for a in sys.argv[2:]]
    for m in ms:
        sm=sig(m); best=None; cnt=0; nS=0
        for (B,d) in ancestors(2*m,m,2*K*m,J):
            cnt+=1
            if inS(B):
                nS+=1
                L=d+1+sig(9*B-1)
                if best is None or L<best[0]: best=(L,B,d,sig(9*B-1))
        print(m,'sig(m)=',sm,'sig(2m)=',sm+1,'cands10mod144=',cnt,'inS=',nS,'best one-gate (len,B,climb,sig(9B-1))=',best,flush=True)
