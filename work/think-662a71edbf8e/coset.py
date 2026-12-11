# for d with <2,3> proper in (Z/d)^*: cycles (n<LIM, prime to d) per coset; does T_jump hold (one cycle per coset)?
from math import gcd
LIM=60000
res=[]
for d in range(5,400,2):
    if d%3==0: continue
    H={1};fr=[1]
    while fr:
        x=fr.pop()
        for g in (2,3):
            y=x*g%d
            if y not in H: H.add(y);fr.append(y)
    phi=sum(1 for n in range(1,d) if gcd(n,d)==1)
    if phi==len(H): continue
    def T(n): return n//2 if n%2==0 else (3*n+d)//2
    memo={}
    def cyc(n):
        p=[];x=n;seen={}
        while x not in memo and x not in seen: seen[x]=len(p);p.append(x);x=T(x)
        c=memo[x] if x in memo else min(p[seen[x]:])
        for y in p: memo[y]=c
        return c
    cs=sorted({cyc(n) for n in range(1,LIM) if gcd(n,d)==1})
    rep={}
    for c in cs:
        k=min(c*h%d for h in H); rep.setdefault(k,[]).append(c)
    res.append((d,phi//len(H),len(cs),max(len(v) for v in rep.values()),rep))
ok=[r for r in res if r[3]==1]
print('d<400 with proper <2,3>:',len(res),'; with at most one cycle per coset (n<%d):'%LIM,[(r[0],r[1],r[4]) for r in ok])
