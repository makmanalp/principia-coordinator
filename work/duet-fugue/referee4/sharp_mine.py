"""Duet Fugue: sharpness of K <= T°(l+1): admissible two-level words with small T° whose K gap lists are distinct
already at length l close to the floor ceil(K/T°)-1. Random cuts + local search (my own code)."""
import random, sys
from math import gcd
def lmin(K,S,H):
    s=S%K; f=S//K
    E=[f+(1 if j>=K-s else 0)+H[j]-H[(j+s)%K] for j in range(K)]
    if min(E)<1: return None          # admissible: every gap e_i >= 1
    for l in range(1,K+1):
        if len({tuple(E[(j-k*s)%K] for k in range(1,l+1)) for j in range(K)})==K: return l
    return None
def Tcirc(K,H):
    T=sum(1 for j in range(K-1) if H[j]!=H[j+1]); W=abs(H[K-1]+1-H[0]); return T+(W>0)
def word(K,cuts,start):
    H=[];lev=start;prev=0
    for c in cuts+[K]: H+=[lev]*(c-prev); prev=c; lev=1-lev
    return H
random.seed(int(sys.argv[3]) if len(sys.argv)>3 else 1)
K,S=int(sys.argv[1]),int(sys.argv[2])
for target in (3,5,9,17):
    print("target",target,flush=True) if False else None
    floor=-(-K//target)-1; best=None
    for trial in range(int(sys.argv[4]) if len(sys.argv)>4 else 3000):
        # number of cuts T in {target-1, target}; T° = T or T+1 depending on wrap
        T=random.choice((target-1,target)); cuts=sorted(random.sample(range(1,K),T)); st=random.randrange(2)
        H=word(K,cuts,st)
        if Tcirc(K,H)!=target: continue
        l=lmin(K,S,H)
        if l is None: continue
        # local search: move one cut by +-1
        improved=True
        while improved:
            improved=False
            for i in range(len(cuts)):
                for dlt in (-1,1):
                    c2=cuts[:]; c2[i]+=dlt
                    if c2[i]<=0 or c2[i]>=K or len(set(c2))<len(c2): continue
                    c2.sort(); H2=word(K,c2,st)
                    if Tcirc(K,H2)!=target: continue
                    l2=lmin(K,S,H2)
                    if l2 is not None and l2<l: cuts,l,improved=c2,l2,True
        if best is None or l<best[0]: best=(l,cuts,st)
        if best[0]==floor: break
    if best: print("K=%d S=%d T°=%d floor=%d  best lmin=%d  ratio=%.2f  cuts=%s start=%d"%(K,S,target,floor,best[0],best[0]/max(floor,1),best[1],best[2]),flush=True)
    else: print("K=%d T°=%d: none found"%(K,target))
