# (i) connectivity of G_d (x~2x, x~3x+d on positive n prime to d) for all d<LIMD prime to 6
# (ii) T_dyad failures in 3x+1091
import sys
from math import gcd
def conn(d):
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
    for mult in (8,64,512,4096):
        BOUND=mult*d
        for s in seeds:
            front=[s];seen={s}
            while front:
                x=front.pop()
                for y in (2*x,3*x+d):
                    if y<=BOUND and y not in seen:
                        seen.add(y);front.append(y)
                        a,b=find(s),find(reduce(y))
                        if a!=b: par[a]=b
        nc=len({find(s) for s in seeds})
        if nc<=1: return len(seeds),nc,mult
    return len(seeds),nc,mult
bad=[];mm=0;cnt=0
for d in range(5,int(sys.argv[1]),2):
    if d%3==0: continue
    cnt+=1
    ns,nc,mult=conn(d); mm=max(mm,mult)
    if nc>1: bad.append((d,ns,nc))
print('d prime to 6, 5<=d<%s: %d values; not connected within 4096d:'%(sys.argv[1],cnt),bad,'max excursion multiple needed',mm)
d=1091
def T(n): return n//2 if n%2==0 else (3*n+d)//2
memo={}
def cyc(n):
    p=[];x=n;seen={}
    while x not in memo and x not in seen: seen[x]=len(p);p.append(x);x=T(x)
    c=memo[x] if x in memo else min(p[seen[x]:])
    for y in p: memo[y]=c
    return c
f=[];t=0
for g in range(0,8):
  for c in (1,9):
    for k in range(1,25):
      for w in range(1,40000,2):
        v=3**g*w-d
        if gcd(w,d)!=1 or v<=0: continue
        t+=1;u=d+c*2**k*w
        if cyc(u)!=cyc(v): f.append((max(u,v),g,c,k,w,v,cyc(v),u,cyc(u)))
f.sort()
print('T_dyad d=1091 box g<8,k<25,n\'<40000 odd: %d failing of %d; smallest (max,g,c,k,n\',node,cyc,dyad,cyc):'%(len(f),t),f[:3])
