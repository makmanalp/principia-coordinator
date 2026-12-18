# sanity: |U ∩ E| <= (L+1)|T^L E| for arbitrary maps (no preimage bound)
import random
random.seed(1); bad=0
for trial in range(20000):
    N=random.randint(1,12); T=[random.randrange(N) for _ in range(N)]
    E=set(random.sample(range(N),random.randint(1,N))); L=random.randint(0,5)
    def it(x,t):
        for _ in range(t): x=T[x]
        return x
    S={it(e,L) for e in E}; U=set()
    for s in S:
        x=s
        while x not in U: U.add(x); x=T[x]
    if len(U&E)>(L+1)*len(S): bad+=1
print("violations",bad)
