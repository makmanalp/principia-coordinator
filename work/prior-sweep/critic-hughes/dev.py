import math
from fractions import Fraction
W=[1]; cur={0:1}
for i in range(1,81):
    nxt={}
    for j,v in cur.items():
        for jj in (j,j+1):
            if 3**jj>2**i: nxt[jj]=nxt.get(jj,0)+v
    cur=nxt; W.append(sum(cur.values()))
def load(f):
    d={}
    for line in open(f):
        p=line.split()
        if p and p[0]!='K': d[int(p[0])]=(int(p[1]),int(p[2]))
    return d
for K in (20,24,26,28,30,32,34):
    try: d=load("out_%d_1.txt"%K)
    except Exception: continue
    if len(d)<2*K: continue
    dev=max(abs(d[u][0]/float(Fraction(2**K*W[u],2**u))-1) for u in range(K,2*K+1))
    u=(4*K)//3
    print(K,"max |N/model-1| over K<=u<=2K: %.5f"%dev, " N(K)=%d N(4K/3)=%d N(2K)=%d NB(1.515K)=%d"%(d[K][0],d[u][0],d[2*K][0],d[K+int(0.515*K)][1]))
