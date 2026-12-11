import random
T=lambda n: n//2 if n%2==0 else (3*n+1)//2
def pw(k): return 3**k
for B in [1370+4096*random.randrange(1,10**30) for _ in range(5)]:
    X,Y=B,9*B-1;a=b=0
    for j in range(12):
        a+=X%2;b+=Y%2;X,Y=T(X),T(Y)
    d=b+2-a; e=pw(max(-d,0))*Y-pw(max(d,0))*X
    print(a,b,d,e)
# abstract walk
def step(d,e,p,q):
    if p==q==0: return d,e//2
    if p==q==1: return d,((3*e+1-3**d) if d>=0 else (3*e+3**(-d)-1))//2
    if p==1: return d-1,((e-3**(d-1)) if d>=1 else 3*e-1)//2
    return d+1,((3*e+1) if d>=0 else (e+3**(-d-1)))//2
def choose(d,e):
    if e%2==0: return 1,1
    if d%2==0:
        q=1 if e%4==1 else 0; return 1-q,q
    q=0 if d>0 else 1; return 1-q,q
d,e=6,-523; ds=set(); m=0
for n in range(3000):
    p,q=choose(d,e); d,e=step(d,e,p,q); ds.add(d)
print(sorted(ds))
