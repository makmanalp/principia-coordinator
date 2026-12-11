# automaton for return words: u=T^j(c), v=T^j(9c-1) = 3^(2+e) u - delta.  count paths (0,1)->(0,16)
import sys
from fractions import Fraction as Fr
OM=int(sys.argv[1]); NM=int(sys.argv[2]); pre=sys.argv[3] if len(sys.argv)>3 else ''
def par(d): # 2-adic parity of d in Z[1/3]
    return d.numerator&1
def step(e,d,ub):
    al=Fr(3)**(2+e)
    if par(d)==0:
        return (e,d/2,0) if ub==0 else (e,(3*d+al-1)/2,1)
    else:
        return (e+1,(3*d-1)/2,1) if ub==0 else (e-1,(d+al/3)/2,0)
cur={(0,Fr(1),0):1}
tot={}
for n in range(1,NM+1):
    nxt={}
    for (e,d,ou),cnt in cur.items():
        for ub in ((0,1) if n>len(pre) else (int(pre[n-1]),)):
            e2,d2,vb=step(e,d,ub)
            ou2=ou+ub; ov2=ou2+e2
            if ou2>OM or ov2>OM: continue
            k=(e2,d2,ou2); nxt[k]=nxt.get(k,0)+cnt
    cur=nxt
    hits={ou:c for (e,d,ou),c in cur.items() if e==0 and d==16}
    if hits: tot[n]=hits
    print(n,len(cur),sum(cur.values()),hits,flush=True)
