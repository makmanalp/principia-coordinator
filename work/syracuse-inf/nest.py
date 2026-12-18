#!/usr/bin/env python3
# nest.py -- Dingus136: greedy nested chains and child/parent ratios from dumped phi_k arrays.
import sys, mmap, struct
S=sys.argv[1]; K=int(sys.argv[2])
PH={}
def phi(k,c):
    if k==0: return 1.0
    if k not in PH:
        f=open(f"{S}/phi_{k}.bin","rb"); PH[k]=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
    return struct.unpack_from('d',PH[k],8*(c%3**k))[0]
# greedy chain from each start mod 9
for start in (7,5,1,8):
    c=start; k=2; line=[]
    while k<K:
        kids=[(phi(k+1,c+j*3**k),c+j*3**k) for j in range(3)]
        v,c2=min(kids); line.append("%.4f(r=%.3f)"%(v,v/phi(k,c))); c=c2; k+=1
    print("greedy from",start,":"," ".join(line)); print("   end class",c)
# backtrack: ancestors of global argmin at level K
mn=min(((phi(K,c),c) for c in range(3**K) if c%3) ) if K<=13 else None
if mn:
    v,c=mn; print("argmin at K",K,c,v); print("  ancestors:"," ".join("%.4f"%phi(k,c) for k in range(1,K+1)))
