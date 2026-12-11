import sys
from game import solve
P=int(sys.argv[1]); K=int(sys.argv[2])
openc=[1,2]; tot=0; rows=[]
for p in range(1,P+1):
    still=[];n=0;nd=0
    for v0 in openc:
        r=solve(v0,p,K)
        if r is None: still.append(v0)
        else:
            n+=1; tot+=2.0**-p
            if len(r)>1: rows.append((p,v0,r))
            else: nd+=1
    print(f"p={p} new {n} direct {nd} open {len(still)} share {tot:.5f}",flush=True)
    openc=still+[v+(1<<p) for v in still]
import collections
c=collections.Counter()
for p,v0,r in rows:
    M=1<<p
    key=tuple((h[0],h[1],f"{h[2][0]}/{M}") for h in r[:-1])
    c[tuple(f"{h[2][0]}/{M}" if False else (h[2][0]*1.0/M) for h in r[:-1])]+=1
    print(p,v0,[(h[0],h[1],h[2]) for h in r[:-1]],r[-1])
print(c.most_common(20))
