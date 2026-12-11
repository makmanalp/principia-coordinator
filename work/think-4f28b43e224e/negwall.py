# negative wall points of F1: u = 1346 mod 2187, u<0, wall u ~ 2u+1 (-> 3u+2)
import sys
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def flow(x):
    # return (cycle, n, e): first time reaching min-abs cycle element -1/-5/-17
    n=e=0
    while x not in (-1,-5,-17):
        if x%2: e+=1
        x=T(x); n+=1
        if n>10**5: raise Exception
    return x,n,e
res=[]
cnt={}
for k in range(1,int(sys.argv[1])+1):
    u=1346-2187*k
    c1,n,e=flow(u); c2,n2,e2=flow(3*u+2)
    cnt[(c1,c2)]=cnt.get((c1,c2),0)+1
    if c1==-1 and c2==-1:
        delta=(e2+1-n2)-(e-n)
        m0=max(n,n2)
        G0=e+7+m0-n   # grade of lower arm at clock m0 (N=2^m0*3^7*M)
        res.append((delta,G0,u,n,e,n2,e2))
print(cnt)
best={}
for r in res:
    d=r[0]
    if d not in best or r[1]<best[d][1]: best[d]=r
for d in sorted(best): print(best[d])
