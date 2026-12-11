# joinability <=> Meet check on small numbers, by bounded BFS of reducts (all rewrite orders).
import sys; sys.path.insert(0,'.')
from srs import *
def reducts(s,q,maxn):
    seen={s}; fr=[s]
    while fr and len(seen)<maxn:
        nx=[]
        for x in fr:
            for _,y in steps(x,q):
                if y not in seen: seen.add(y); nx.append(y)
        fr=nx
    return seen
def orbit(n,q,k=2000):
    o=set()
    for _ in range(k):
        if n in o: break
        o.add(n); n=Tq(n,q)
    return o
for q,N in ((1,40),(5,40),(7,30)):
    bad=0; tot=0; joined=0
    R={n:reducts(canon(n,q),q,6000) for n in range(1,N)}
    O={n:orbit(n,q) for n in range(1,N)}
    for x in range(1,N):
        for y in range(x+1,N):
            j=bool(R[x]&R[y]); m=bool(O[x]&O[y]); tot+=1; joined+=j
            if j and not m: bad+=1          # soundness violation
            if m and not j: bad+=0          # may be BFS cutoff; count separately
    miss=sum(1 for x in range(1,N) for y in range(x+1,N) if (O[x]&O[y]) and not (R[x]&R[y]))
    print("q",q,"pairs",tot,"joinable(found)",joined,"join-without-meet",bad,"meet-but-join-not-found(BFS cutoff)",miss)
