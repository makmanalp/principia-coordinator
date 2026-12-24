import itertools
from math import gcd
exec(open('lemma2.py').read().split("random.seed(7)")[0])
c1=c2=c3=0; wit=None
for K in range(2,8):
    for S in range(K+1,2*K):
        if gcd(S,K)!=1: continue
        for H in itertools.product(range(3),repeat=K):
            H=list(H); s,b,E,T,W,To=stats(K,S,H)
            for l in range(1,K+2):
                G={tuple(E[(j-k*s)%K] for k in range(1,l+1)) for j in range(K)}
                if len(G)>max(T,1)*(l+1): c1+=1; wit=wit or (K,S,H,l,len(G),T)
                if len(G)>To*l: c3+=1
print("W dropped (slope T): violations",c1,"e.g.",wit,"; T°*l in place of T°(l+1): violations",c3)
