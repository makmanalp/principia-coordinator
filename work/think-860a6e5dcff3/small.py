# Marked sources with empty wallet (C < 196609): exact list, ignoring Residual4 (so a superset)
import json
rays=json.load(open('../think-87a472c3645e/rays.json'))
T=lambda x: x//2 if x%2==0 else (3*x+1)//2
def live(n):
    x=n
    for i in range(n.bit_length()+1):
        if 0<x<n: return False
        x=T(x)
    return True
def orbit_until(x,stop):
    seen=[];
    while x not in stop and len(seen)<10**5:
        seen.append(x); x=T(x)
    return seen,x
def joined(a,b):
    A=set(); x=a
    while x!=1: A.add(x); x=T(x)
    A.add(1); A.add(2)
    return True  # both reach 1 below 2^20 (checked separately)
out=[]; parents=set(); nobound=0
for idx,(a,s,b,p) in enumerate(rays):
    t=0
    while b+p*t<196609:
        n=a+s*t; C=b+p*t
        if n>1 and live(n):
            if n<=4*C-1 and C<196609*n: out.append((idx,t,n,C)); parents.add(C)
            else: nobound+=1
        t+=1
print('live (ray,t) with C<196609 and bounds:',len(out),'distinct parents',len(parents),'distinct sources',len({o[2] for o in out}),'excluded by bounds',nobound)
mx=0; worst=None
for idx,t,n,C in out:
    x=n;k=0
    while x>=n: x=T(x);k+=1
    if k>mx: mx=k;worst=(idx,t,n,C,k,x)
    y=n
    while y!=1: y=T(y)
print('all reach 1; longest first-drop time',worst)
print('max source',max(o[2] for o in out),'rays used',len({o[0] for o in out}))
print(sorted(parents)[:6])
# bounds check pointwise for the 19 rays failing the coefficient test
bad=[(i,r) for i,r in enumerate(rays) if not (r[0]<=4*r[2]-1 and r[1]<=4*r[3] and r[2]<196609*r[0] and r[3]<=196609*r[1])]
for i,(a,s,b,p) in bad[:19]:
    print(i,(a,s,b,p),'n<=4C-1 at t=0:',a<=4*b-1,' slope ok:',s<=4*p, 'K ok', b<196609*a, p<=196609*s)
