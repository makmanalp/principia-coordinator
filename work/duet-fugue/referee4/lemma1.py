import random, itertools
from math import gcd
def test(K,S,H):
    A=set((b+K*H[b])%S for b in range(K))
    T=sum(1 for j in range(K-1) if H[j]!=H[j+1]); V=sum(abs(H[j+1]-H[j]) for j in range(K-1))
    W=abs(H[K-1]+1-H[0]); To=T+(W>0); Vo=V+W
    w=[1 if ((-K*t)%S) in A else 0 for t in range(S)]
    # identity check: template times t=floor(iS/K) have phi(t)=iS mod K
    for i in range(K):
        t=i*S//K; assert (-K*t)%S==(i*S)%K
    bad=0
    for m in range(1,S+1):
        p=len({tuple(w[(t+k)%S] for k in range(m)) for t in range(S)})
        if p>To*m+Vo: bad+=1
    return bad
random.seed(11); tot=bad=0
for K in range(2,7):
    for S in range(K+1,2*K):
        if gcd(S,K)!=1: continue
        for H in itertools.product(range(3),repeat=K): bad+=test(K,S,list(H)); tot+=1
for _ in range(600):
    K=random.randint(7,40); S=round(K*1.585)+random.randint(0,2)
    if gcd(S,K)!=1 or not K<S<2*K: continue
    L=random.randint(2,4); H=[random.randrange(L) for _ in range(K)] if random.random()<0.5 else [random.randrange(L)]*K
    if random.random()<0.5:
        c=random.randrange(1,K); H=[random.randrange(L)]*c+[random.randrange(L)]*(K-c)
    bad+=test(K,S,H); tot+=1
print("Lemma 1: level functions",tot,"violations",bad)
