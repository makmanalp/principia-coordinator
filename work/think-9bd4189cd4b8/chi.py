#!/usr/bin/env python3
"""3n+d worlds: invariant chi(n) = (g=gcd(n,d), coset of n/g in (Z/(d/g))^*/<2,3>).
Checks (exact integers): chi constant on T_d-components; F_d edges comp(4m-d)->comp(64m-d) and
Q_d pairs comp(B)->comp(9B-d), B=10d+144j preserve chi; F-graph restricted to each chi-fibre is
strongly connected (so F-closed unions of components == unions of chi-fibres)."""
import sys
from math import gcd
sys.setrecursionlimit(10000)
def coset_rep(d):
    # map r in (Z/d)^* -> min element of r*<2,3>
    rep={}
    for r in range(1,d+1) if d>1 else [0]:
        if d>1 and gcd(r,d)!=1: continue
        if r%d in rep: continue
        orb={r%d}; st=[r%d]
        while st:
            x=st.pop()
            for y in (2*x%d,3*x%d):
                if y not in orb: orb.add(y); st.append(y)
        m=min(orb)
        for x in orb: rep[x]=m
    return rep
def world(d,M,J):
    memo={}
    def comp(n):
        path=[]; seen={}
        x=n
        while x not in memo and x not in seen:
            seen[x]=len(path); path.append(x)
            x = x//2 if x%2==0 else (3*x+d)//2
        if x in memo: c=memo[x]
        else: c=min(path[seen[x]:])
        for y in path: memo[y]=c
        return c
    reps={}
    def chi(n):
        g=gcd(n,d); e=d//g
        if e not in reps: reps[e]=coset_rep(e)
        return (g, reps[e][(n//g)%e])
    edges=set(); fib={}; bad=0
    def reg(n):
        c=comp(n); k=chi(n)
        if fib.setdefault(c,k)!=k: raise SystemExit(f"chi not constant d={d} n={n}")
        return c
    for m in range(d//4+1,M):
        a=reg(4*m-d); b=reg(64*m-d)
        if fib[a]!=fib[b]: bad+=1
        edges.add((a,b))
    qp=set()
    for j in range(J):
        B=10*d+144*j
        a=reg(B); b=reg(9*B-d)
        if fib[a]!=fib[b]: bad+=1
        qp.add((a,b))
    comps=sorted(fib)
    adj={c:set() for c in comps}
    for a,b in edges: adj[a].add(b)
    def clos(c):
        s={c}; st=[c]
        while st:
            x=st.pop()
            for y in adj[x]:
                if y not in s: s.add(y); st.append(y)
        return s
    cl={c:clos(c) for c in comps}
    fibres={}
    for c in comps: fibres.setdefault(fib[c],set()).add(c)
    # F-closure of each comp equals its whole fibre?
    transitive=all(cl[c]==fibres[fib[c]] for c in comps)
    qfail=sum(1 for a,b in qp if b not in cl[a])
    return dict(d=d,ncomp=len(comps),nfib=len(fibres),bad=bad,transitive=transitive,qfail=qfail,
                fibres={k:sorted(v) for k,v in fibres.items()},
                nontrans=[(c,sorted(cl[c]),sorted(fibres[fib[c]])) for c in comps if cl[c]!=fibres[fib[c]]])
if __name__=="__main__":
    M=int(sys.argv[1]); J=int(sys.argv[2]); ds=[int(x) for x in sys.argv[3:]] or [d for d in range(1,200) if gcd(d,6)==1]
    for d in ds:
        r=world(d,M,J)
        # fibres with g<d (exclude the embedded 3n+1 copy g=d)
        nf=sum(1 for k in r['fibres'] if k[0]<d)
        print(f"d={d} comps={r['ncomp']} fibres={r['nfib']} (non-integer fibres {nf}) chi-violations={r['bad']} F-transitive-in-fibres={r['transitive']} Qfail={r['qfail']}",flush=True)
        if d in (23,47,307): print("   ",r['fibres'])
        for t in r['nontrans'][:3]: print("    NONTRANS",t)
