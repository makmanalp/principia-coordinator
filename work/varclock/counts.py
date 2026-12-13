import sys
sys.path.insert(0,'<repo>/work/varclock')
from relauto import *
from collections import defaultdict, deque
def counts(st,D):
    cur={st:1}; merged=0; out=[]
    for j in range(1,D+1):
        nxt=defaultdict(int)
        for s,w in cur.items():
            for b in (0,1): nxt[step(s,b)]+=w
        merged=merged*2+nxt.pop(MERGE,0); cur=nxt; out.append(merged)
    return out
print("merged classes of 2^k below state (1,2,1) [node 87/97 cell], k=1..12:",counts((1,2,1),12))
print("note n-39fd7aa693, node 87, k=2..10: 1,3,7,15,31,63,128,261,531")
# reachability of MERGE from every state at depth<=D0 of the cell, within L more steps
def dist_to_merge(st,L):
    seen={st}; fr=[st]
    for d in range(1,L+1):
        nf=[]
        for s in fr:
            for b in (0,1):
                t=step(s,b)
                if t==MERGE: return d
                if t not in seen: seen.add(t); nf.append(t)
        fr=nf
    return None
st0=step(step(START,0),1)
D0=int(sys.argv[1]); L=int(sys.argv[2])
level={st0}; allst={st0}
for j in range(D0):
    level={step(s,b) for s in level for b in (0,1)}-{MERGE}
    allst|=level
print("states within depth",D0,":",len(allst))
worst=defaultdict(int); bad=[]
for s in allst:
    d=dist_to_merge(s,L)
    if d is None: bad.append(s)
    else: worst[d]+=1
print("distance-to-merge histogram:",sorted(worst.items()))
print("no merge within",L,":",len(bad),sorted(bad,key=lambda s:(s[0],abs(s[1])))[:40])
