# Which sub-families of the link x ~ 3x+d already connect all cycles of the 3x+d model?
# T_d(x)=x/2 (x even), (3x+d)/2 (x odd), on positive x with gcd(x,d)=1.
# families: crest  : x even           (project crest link: y ~ 9y+2d, x=2y)
#           cadogan: x even, x==d mod 3 (Cadogan 2000: 3n+1 ~ 9n+4, n odd, transported)
#           burson : x odd, x ~ 3x+2d  (Burson 2019: n ~ 3n+2, n odd, transported)
#           compl  : x even, x!=d mod 3 (complement of cadogan inside crest)
import sys
from math import gcd
def run(d, N):
    cache = {}
    def label(x):
        path = []
        while x not in cache:
            if x in path_set: 
                # found new cycle
                i = path.index(x); m = min(path[i:])
                for y in path: cache[y] = m
                return m
            path.append(x); path_set.add(x)
            x = x//2 if x % 2 == 0 else (3*x+d)//2
        m = cache[x]
        for y in path: cache[y] = m
        return m
    labs = set(); edges = {k: set() for k in ('crest','cadogan','burson','compl')}
    for x in range(1, N+1):
        if gcd(x, d) != 1: continue
        path_set = set(); a = label(x); labs.add(a)
        if x % 2 == 0:
            path_set = set(); b = label(3*x+d); labs.add(b)
            if a != b:
                edges['crest'].add((a,b))
                edges['cadogan' if (x-d) % 3 == 0 else 'compl'].add((a,b))
        else:
            path_set = set(); b = label(3*x+2*d); labs.add(b)
            if a != b: edges['burson'].add((a,b))
    def comps(E):
        par = {l:l for l in labs}
        def f(u):
            while par[u]!=u: par[u]=par[par[u]]; u=par[u]
            return u
        for a,b in E: par[f(a)] = f(b)
        return len({f(l) for l in labs})
    # cosets of <2,3> in (Z/d)^*
    units = [u for u in range(1,d) if gcd(u,d)==1]; seen=set(); idx=0
    for u in units:
        if u in seen: continue
        idx += 1; st=[u]
        while st:
            v=st.pop()
            if v in seen: continue
            seen.add(v); st += [2*v%d, 3*v%d]
    print(f"d={d} N={N} cycles={len(labs)} index<2,3>={idx} comps: " + " ".join(f"{k}={comps(E)}" for k,E in edges.items()))
for d in map(int, sys.argv[2:]): run(d, int(sys.argv[1]))
