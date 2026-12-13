import sys
sys.path.insert(0,'<repo>/work/varclock')
from relauto import *
from collections import defaultdict
from functools import lru_cache
def frac(st,D):
    cur={st:1}; merged=0
    for j in range(D):
        nxt=defaultdict(int)
        for s,w in cur.items():
            for b in (0,1): nxt[step(s,b)]+=w
        merged=merged*2+nxt.pop(MERGE,0); cur=nxt
    return merged/2**D
def bits_of_class(r,k):
    # parity vector of y=r mod 2^k for k steps
    y=r; out=[]
    for _ in range(k):
        out.append(y&1); y=T(y)
    return out
def state_of(r,k):
    st=START
    for b in bits_of_class(r+ (1<<200)*0,k): st=step(st,b)
    return st
# node 87 / 97 cells
for r,k in ((38,7),(166,8),(38,8)):
    # parity vector needs y mod 2^k: use representative r + 2^k*big to avoid small-number artefacts
    y=r+(1<<k)*((1<<60)+12345); st=START; v=[]
    for _ in range(k):
        v.append(y&1); st=step(st,y&1); y=T(y)
    print(r,k,''.join('EO'[b] for b in v),st, 'merge frac within 26 more:',frac(st,26))
# tree of the cell: depth up to 9 bits
print("cylinders of y=6 mod 8 by bits; state; merged frac within 24 more steps")
D=int(sys.argv[1]) if len(sys.argv)>1 else 8
for k in range(4,D+1):
    for r in range(6,1<<k,8):
        y=r+(1<<k)*((1<<60)+12345); st=START; v=[]
        for _ in range(k):
            v.append(y&1); st=step(st,y&1); y=T(y)
        f=frac(st,22)
        if k==D or f>0.3: print(k,r,''.join('EO'[b] for b in v),st,round(f,4))
