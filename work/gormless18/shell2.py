import sys, random
from collections import Counter
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def orbit(n,steps):
    o=[n]
    for _ in range(steps): n=T(n); o.append(n)
    return o
def B(k,u):
    g=(1<<k)*u; assert g%3==2; return 82+288*((g-2)//3)
random.seed(2); UB=300; DM=240; J=10
Ds=[10,20,40,80,160,240]
fo=[];ho=[];ctl=Counter();N=0;lowonly=Counter();uponly=Counter();hj=Counter()
def first_meet(oa,ob):  # min over meeting of max offset index; lists are post-regime
    pos={}
    for i,x in enumerate(oa):
        pos.setdefault(x,i)
    best=None
    for j,x in enumerate(ob):
        if x in pos and x>2:
            m=max(pos[x],j)
            if best is None or m<best: best=m
    return best
for k in range(44,44+22):
    cnt=0
    while cnt<120:
        u=random.getrandbits(UB)|1
        if ((1<<k)*u)%3!=2: continue
        cnt+=1; N+=1
        b=B(k,u); n=k+5+DM
        ob=orbit(b,n)[k+5:]; ou=orbit(9*b-1,n)[k+5:]
        f=next((i for i in range(DM+1) if ob[i]==ou[i]),None)
        fo.append(f)
        best=None
        for j in range(1,J+1):
            kk=k-2*j; c=B(kk,u)
            m1=first_meet(ob,orbit(c,kk+5+DM)[kk+5:])
            m2=first_meet(ou,orbit(9*c-1,kk+5+DM)[kk+5:])
            if m1 is not None: lowonly[j]+=1
            if m2 is not None: uponly[j]+=1
            if m1 is not None and m2 is not None:
                m=max(m1,m2)
                if best is None or m<best: best=m; bj=j
        ho.append(best)
        if best is not None: hj[bj]+=1
        # control: random smaller caller with unrelated u
        u2=random.getrandbits(UB)|1
        kk=k-2
        if ((1<<kk)*u2)%3!=2: u2+=2
        if ((1<<kk)*u2)%3!=2: u2+=2
        c=B(kk,u2)
        if first_meet(ob,orbit(c,kk+5+DM)[kk+5:]) is not None: ctl['low']+=1
print("N",N)
for D in Ds:
    F=sum(1 for f in fo if f is not None and f<=D)
    H=sum(1 for f,h in zip(fo,ho) if h is not None and h<=D)
    HU=sum(1 for f,h in zip(fo,ho) if not(f is not None and f<=D) and h is not None and h<=D)
    print("D",D,"fused",F,"helper(any)",H,"helper & not fused",HU,"paid frac",round((F+HU)/N,4))
print("lower-arm meets by j",dict(lowonly)); print("upper-arm meets by j",dict(uponly)); print("best j",dict(hj)); print("control",dict(ctl))
