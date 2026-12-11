d=1091;K=196609
def T(n): return n//2 if n%2==0 else (3*n+d)//2
def info(x):
    seen={};p=[];y=x
    while y not in seen: seen[y]=len(p);p.append(y);y=T(y)
    cyc=p[seen[y]:]
    return min(cyc),len(cyc),min(p),max(p),seen[y]
B=2138510
print("B/K",B/K)
for x in (B,9*B-d,1):
    print(x,"cycmin,len,orbitmin,orbitmax,preperiod",info(x))
# meet?
def orb(x):
    s=set();y=x
    while y not in s: s.add(y);y=T(y)
    return s
print("meet:",bool(orb(B)&orb(9*B-d)))
