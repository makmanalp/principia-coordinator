# Which hops of the old path are detours on 2-adic refinements of the cell?  Dunce11
import json,sys,math,collections
from fractions import Fraction as Fr
S='<scratch>/'
G=json.load(open(S+'d8graph.json')); H=G['H'];N=G['N'];C=G['C']
def v(n,p):
    e=0
    while n and n%p==0: n//=p; e+=1
    return e
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def endpoint(f,j):
    c,s=f; assert s%(1<<j)==0
    m=1
    for _ in range(j):
        if c%2: m*=3
        c=T(c)
    return (c,m*(s>>j))
def full(f): return endpoint(f,v(f[1],2))
def upper(f): return (9*f[0]-1,9*f[1])
def states(nd,u0,st):
    node=N[nd]; f=node['form']; F=(f[0]+f[1]*u0,f[1]*st)
    out=[full(F)]
    for (g,j,back,prior) in node['edges']:
        gF=(g[0]+g[1]*u0,g[1]*st)
        out.append(full(gF if back else upper(gF)))
    assert out[-1]==full(upper(F))
    return out
def shortest(st):
    """minimal hop list: greedy jump to last index with same state"""
    i=0; keep=[]
    n=len(st)-1
    while i<n:
        j=max(k for k in range(i,n+1) if st[k]==st[i])
        if j==n: break
        keep.append(j+1); i=j+1   # use hop j+1 (1-based)
    return keep
if __name__=='__main__':
    E=int(sys.argv[1])
    for nd in [87,97,1951,1988,2007]:
        n=len(N[nd]['edges'])
        print('node',nd,'hops',n)
        for e in range(0,E+1):
            drop1=0; pat=collections.Counter()
            for u0 in range(1<<e):
                k=shortest(states(nd,u0,1<<e))
                if 1 not in k: drop1+=1
                pat[tuple(k)]+=1
            print('  u mod 2^%d: hop1 droppable on %d/%d residues; patterns %s'%(e,drop1,1<<e,[(''.join(str(x)+',' for x in p),c) for p,c in pat.most_common(4)]))
