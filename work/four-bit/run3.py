import sys,json
from game import solve
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def verify(v0,p,r,N=3000):
    for t in range(N):
        v=v0+(t<<p); cur=9*v-1
        for h in r[:-1]:
            s,m,_=h
            for _ in range(s): cur=T(cur)
            Nn=cur<<m
            assert Nn%9==8
            g=(Nn+1)//9
            assert 0<g and (g<v or t==0),(v0,p,t)
            if t==0 and g>=v: assert v<10**6
            cur=3*Nn+2
        for _ in range(r[-1][1]): cur=T(cur)
        y=27*v-1; ok=False
        for _ in range(p+8):
            if y==cur: ok=True;break
            y=T(y)
        assert ok,(v0,p,t)
    return True
P=int(sys.argv[1]); K=int(sys.argv[2])
openc=[1,2]; tot=0; toth=0; rows=[]
for p in range(1,P+1):
    still=[];n=0;nd=0
    for v0 in openc:
        r=solve(v0,p,K)
        if r is None: still.append(v0)
        else:
            verify(v0,p,r,2000 if p<=10 else 200)
            n+=1; tot+=2.0**-p
            if len(r)>1: rows.append((p,v0,r)); toth+=2.0**-p
            else: nd+=1
    print(f"p={p} new {n} direct {nd} open {len(still)} share {tot:.5f} helper-share {toth:.5f}",flush=True)
    openc=still+[v+(1<<p) for v in still]
json.dump({"rows":rows,"open":openc,"P":P},open(f"res_P{P}_K{K}.json","w"))
for p,v0,r in rows:
    if p<=11: print(p,v0,[(h[0],h[1],h[2]) for h in r[:-1]],r[-1])
