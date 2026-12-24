"""Duet Fugue: test Lemma 2 of n-f36686c343 (gap lists <= T°(l+1), pair lists <= (T+1)l+1) on level functions."""
import random, itertools, sys
from math import gcd
def stats(K,S,H):
    s=S%K; f=S//K
    b=lambda j: f+(1 if j>=K-s else 0)
    E=[b(j)+H[j]-H[(j+s)%K] for j in range(K)]
    T=sum(1 for j in range(K-1) if H[j]!=H[j+1]); W=abs(H[K-1]+1-H[0]); To=T+(1 if W>0 else 0)
    return s,b,E,T,W,To
def check(K,S,H,lmax):
    s,b,E,T,W,To=stats(K,S,H); bad=0; eq=0
    for l in range(1,lmax+1):
        G={tuple(E[(j-k*s)%K] for k in range(1,l+1)) for j in range(K)}
        P={tuple((b((j-k*s)%K),H[(j-k*s)%K]) for k in range(1,l+1)) for j in range(K)}
        if len(G)>To*(l+1) or len(P)>(T+1)*l+1: bad+=1
        if len(G)==To*(l+1): eq+=1
    return bad,eq
random.seed(7); tot=bad=eq=0
# exhaustive small: K<=7, S in (K, 2K) coprime, L=2,3
for K in range(2,8):
    for S in range(K+1,2*K):
        if gcd(S,K)!=1: continue
        for L in (2,3):
            for H in itertools.product(range(L),repeat=K):
                bd,e=check(K,S,list(H),K+2); bad+=bd; eq+=e; tot+=1
# random: K up to 80, S near K*log2(3), L up to 5
for _ in range(4000):
    K=random.randint(8,80); S=round(K*1.58496)+random.randint(0,3)
    if gcd(S,K)!=1 or not (K<S<2*K): continue
    L=random.randint(2,5); mode=random.random()
    if mode<0.5:  # few runs
        cuts=sorted(random.sample(range(1,K),random.randint(0,min(6,K-1)))); H=[];lev=random.randrange(L);prev=0
        for c in cuts+[K]: H+= [lev]*(c-prev); prev=c; lev=random.randrange(L)
    else: H=[random.randrange(L) for _ in range(K)]
    bd,e=check(K,S,H,min(K,25)); bad+=bd; eq+=e; tot+=1
print("level functions tested:",tot," violations:",bad," gap-list equality cases:",eq)
