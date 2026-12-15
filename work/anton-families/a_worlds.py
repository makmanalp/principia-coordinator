#!/usr/bin/env python3
# Known cycles of odd maps S x=(3x+d)/2^e (positive odd x<=LIM); test every rotation/p for block form; report H vs q-p.
import sys
from a_blocks import v2, Hq
def cycles(d,LIM):
    seen=set(); out=[]
    for x0 in range(1,LIM,2):
        if x0 in seen: continue
        path=[];idx={};x=x0
        while x not in idx and x not in seen and x<10**12:
            idx[x]=len(path); path.append(x); t=3*x+d
            if t<=0: break
            x=t>>v2(t)
        for y in path: seen.add(y)
        if x in idx:
            cyc=path[idx[x]:]; out.append(cyc)
    return out
def gaps(cyc,d):
    return [v2(3*x+d) for x in cyc]
if __name__=="__main__":
    LIM=int(sys.argv[1])
    for d in map(int,sys.argv[2:]):
        cs=cycles(d,LIM); 
        print(f"d={d}: {len(cs)} cycles (start<{LIM})")
        for cyc in cs:
            w=gaps(cyc,d); K=len(w); res=[]
            for r in range(K):
                ww=w[r:]+w[:r]
                for p in range(1,K//2+1):
                    if K%p: continue
                    g=K//p; bl=[ww[i*p:(i+1)*p] for i in range(g)]
                    if any(b[:p-1]!=bl[0][:p-1] for b in bl): continue
                    if len({b[-1] for b in bl})<2: continue
                    H,q=Hq(ww,p); res.append((p,float(H),float(q-p),H>q-p))
            if res:
                best=min(res,key=lambda t:t[1]-t[2])
                print(f"  cycle min={min(cyc)} len={K} gaps={w if K<=12 else str(w[:12])+'...'} blockforms={len(set(res))} e.g. p={best[0]} H={best[1]:.3f} q-p={best[2]:.3f} {'OK(H>q-p)' if best[3] else 'FAILS H>q-p'}  all_ok={all(t[3] for t in res)}")
            else:
                print(f"  cycle min={min(cyc)} len={K}: no block form with common prefix")
