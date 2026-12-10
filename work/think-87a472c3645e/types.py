import json
from fractions import Fraction as Fr
from collections import Counter,defaultdict
rays=[tuple(r) for r in json.load(open('rays.json'))]
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def orb(x,n):
    o=[x]
    for _ in range(n): x=T(x); o.append(x)
    return o
def meet(a,b,n=80):
    oa=orb(a,n); ob=orb(b,n); pos={}
    for j,v in enumerate(ob): pos.setdefault(v,j)
    best=None
    for i,v in enumerate(oa):
        if v in pos:
            return (i,pos[v])
    return None
typ=Counter(); res={}
for idx,(sb,ss,pb,ps) in enumerate(rays):
    L=set();U=set()
    for t in (5,6,7,11,29):   # avoid tiny values that all merge near 1
        s=sb+ss*t; c=pb+ps*t
        L.add(meet(s,c)); U.add(meet(s,9*c-1))
    l = len(L)==1 and None not in L
    u = len(U)==1 and None not in U
    k=('L' if l else '')+('U' if u else '')
    typ[k]+=1; res[idx]=(k,L if l else None,U if u else None)
print(typ)
for i in (0,1,2,3): print(i,rays[i],res[i])
# ratio stats by type
byt=defaultdict(Counter)
for idx,(sb,ss,pb,ps) in enumerate(rays):
    a=Fr(ps,ss); k=res[idx][0]
    byt[k]['<=1/4' if a<=Fr(1,4) else '<1' if a<1 else '<2' if a<2 else '<9' if a<9 else '>=9']+=1
for k,v in byt.items(): print(repr(k),dict(v))
json.dump({i:res[i][0] for i in res},open('types.json','w'))
odd=[(i,rays[i],res[i]) for i in res if res[i][0] in('','LU')][:6]
print(odd)
