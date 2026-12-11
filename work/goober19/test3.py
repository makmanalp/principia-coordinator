def T(x): return x//2 if x%2==0 else (3*x+1)//2
import collections
def mergeclock(h,cap):
    x=82+288*h; y=9*x-1
    for t in range(cap):
        if x==y: return t,x
        x=T(x); y=T(y)
    return None,None
res=collections.Counter(); ex=collections.defaultdict(list)
n=0
for L in range(31,1400,2):
    h=(2**L-2)//3
    t,v=mergeclock(h,L+400); n+=1
    if t is None: res['none<=L+400']+=1
    elif v<=2: res['cycle']+=1
    else:
        d=t-L; res[d]+=1; ex[d].append(L)
print("shells of -2/3, u=1, L odd 31..1399:",n)
for d,c in sorted(res.items(),key=lambda z:-z[1])[:12]:
    print(" clock-L =",d,"count",c,"L mod 22 set:",sorted(set(l%22 for l in ex[d]))[:12] if d in ex else "")
# same for -1 shells
res=collections.Counter()
for L in range(30,700):
    t,v=mergeclock(2**L-1,L+400)
    res['merged<=L+400' if (t is not None and v>2) else 'no']+=1
print("-1 shells L 30..699:",dict(res))
