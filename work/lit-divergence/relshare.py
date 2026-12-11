# Exact-integer check: in 3x+d models with several cycles, compare each component's share
# among all starts of bit-size L with its share inside the stay-up set
# X0 = {n : T^j n >= n for all j <= size(n)}  (the model analogue of the full-clock set).
import sys
from math import gcd
d=int(sys.argv[1]); LMAX=int(sys.argv[2])
def T(n): return n>>1 if n%2==0 else (3*n+d)>>1
N=1<<LMAX
lab=[0]*N   # cycle minimum of the component
def label(n):
    path=[]; x=n
    while True:
        if x<N and lab[x]: l=lab[x]; break
        path.append(x); x=T(x)
        if len(path)>20000:
            # find cycle
            seen={}; y=x
            while y not in seen: seen[y]=1; y=T(y)
            c=[y]; z=T(y)
            while z!=y: c.append(z); z=T(z)
            l=min(c); break
    for p in path:
        if p<N: lab[p]=l
    return l
# seed cycles by brute force from small starts
for n in range(1,N):
    if gcd(n,d)!=1: continue
    if not lab[n]:
        # detect cycle with Floyd when not memoized
        x=n; path=[]; seen=set()
        while True:
            if x<N and lab[x]: l=lab[x]; break
            if x in seen:
                c=[x]; z=T(x)
                while z!=x: c.append(z); z=T(z)
                l=min(c); break
            seen.add(x); path.append(x); x=T(x)
        for p in path:
            if p<N: lab[p]=l
from collections import Counter
for L in range(10,LMAX+1):
    allc=Counter(); upc=Counter()
    for n in range(1<<(L-1),1<<L):
        if gcd(n,d)!=1: continue
        l=lab[n]; allc[l]+=1
        x=n; ok=True
        for j in range(L):
            x=T(x)
            if x<n: ok=False; break
        if ok: upc[l]+=1
    ta=sum(allc.values()); tu=sum(upc.values())
    print(f"d={d} L={L} all={ta} stayup={tu}  "+"  ".join(f"min{l}: {allc[l]/ta:.4f}|{(upc[l]/tu if tu else 0):.4f}({upc[l]})" for l in sorted(allc)),flush=True)
