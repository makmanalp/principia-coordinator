import sys
from math import gcd
d=int(sys.argv[1]); mults=[int(x) for x in sys.argv[2:]]
seeds=[n for n in range(1,d) if n%2 and gcd(n,d)==1 and ((n-d)%3==0 or ((n-2*d)%3==0 and 2*n<d))]
def reduce(n):
    while True:
        if n%2==0: n//=2
        elif n%3==0: n//=3
        elif (n-d)%3==0 and n>d: n=(n-d)//3
        elif (n-2*d)%3==0 and 2*n>d: n=(2*n-d)//3
        else: return n
par={s:s for s in seeds}
def find(x):
    while par[x]!=x: par[x]=par[par[x]];x=par[x]
    return x
def T(n): return n//2 if n%2==0 else (3*n+d)//2
def cyc(n):
    seen={};p=[];x=n
    while x not in seen: seen[x]=len(p);p.append(x);x=T(x)
    return min(p[seen[x]:])
for mult in mults:
    B=mult*d
    for s in seeds:
        front=[s];seen={s}
        while front:
            x=front.pop()
            for y in (2*x,3*x+d):
                if y<=B and y not in seen:
                    seen.add(y);front.append(y)
                    a,b=find(s),find(reduce(y))
                    if a!=b: par[a]=b
    comps={}
    for s in seeds: comps.setdefault(find(s),[]).append(s)
    print('mult',mult,'components',len(comps),[ (len(v),v[:6],sorted({cyc(x) for x in v})[:6]) for v in comps.values() if len(v)<20])
