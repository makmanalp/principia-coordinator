"""Independent checks of draft J claims, from its statements."""
from itertools import product
from math import gcd
def N(w):
    K=w.count('1'); pos=[i for i,b in enumerate(w) if b=='1']
    return sum(2**i*3**(K-j) for j,i in enumerate(pos,1))
def Tstep(x,d): return x//2 if x%2==0 else (3*x+d)//2
bad_rot=bad_d=checked=0; bad_floor=0
for S in range(1,12):
    for t in product('01',repeat=S):
        w=''.join(t); K=w.count('1')
        if K==0: continue
        D=2**S-3**K
        if D<=0: continue
        e=int(w[0]); w2=w[1:]+w[0]
        if 2*N(w2)!=3**e*N(w)+e*D: bad_rot+=1
        ds=D//gcd(D,N(w))
        # least odd d realizing w: search d up to ds
        least=None
        for d in range(1,ds+1,2):
            if (d*N(w))%D: continue
            x=d*N(w)//D; y=x; ok=True
            for b in w:
                if y%2!=int(b): ok=False;break
                y=Tstep(y,d)
            if ok and y==x: least=d;break
        if least!=ds: bad_d+=1
        if N(w)<3**K-2**K: bad_floor+=1
        checked+=1
print('words',checked,'rotation-identity failures',bad_rot,'d* failures',bad_d,'floor failures',bad_floor)
# mutated control: claim d*=D/gcd(D,N+1) should fail
mut=0
for S in range(1,12):
    for t in product('01',repeat=S):
        w=''.join(t);K=w.count('1');D=2**S-3**K
        if K and D>0:
            dm=D//gcd(D,N(w)+1); x=dm*N(w)
            if x% D: mut+=1
print('mutated d (N+1) fails integrality on',mut,'words; e.g.',end=' ')
w='11100';K=3;D=5;print('11100: N',N(w),'D',D,'d*',D//gcd(D,N(w)))
x=19;orb=[x]
for _ in range(5): x=Tstep(x,5);orb.append(x)
print(' T_5 orbit',orb)
# section 3: one-transition surgery
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def reaches(n,u,cap=10**4):
    j=0
    while j<cap:
        if n==u: return j
        if n in (1,2): return None
        n=T(n); j+=1
    return None
fails=0
for u in range(3,400):
    a=next(n for n in range(1,u+1) if reaches(n,u) is not None)
    J=reaches(a,u)
    cyc=[a]; x=a
    for _ in range(J): x=T(x); cyc.append(x)
    if min(cyc)!=a or len(set(cyc))!=J+1 or 1 in cyc or 2 in cyc: fails+=1
print('surgery u in [3,400): failures',fails)
x=9;c=[x]
F=lambda n: 9 if n==20 else T(n)
for _ in range(8): x=F(x); c.append(x)
print('redirect 20->9:',c)
