# exhaustive (no tolerance) enumeration with a<=AMAX of all words from y reaching: success in determined phase, or bp=17 (random entry).
# plus brute-force validation on actual integers.
import sys
from fractions import Fraction
AMAX=int(sys.argv[1]); KN,KD=int(sys.argv[2]),int(sys.argv[3])  # success: u_end*KD... alpha < KN/KD
P=3**19; XR=200
def succ(s2,bp):
    return (KD*2**s2 < KN*3**bp) if s2>=0 else (KD < KN*3**bp*2**(-s2))
res=[];ent=[]
def run(a,bp,s2,Q,tag):
    st=[(a,bp,s2,Q,tag)]
    while st:
        a,bp,s2,Q,w=st.pop()
        if bp<0:
            r=Q%3
            if r==1: continue
            if a<AMAX: st.append((a+1,bp,s2+1,2*Q-1,w+'D'))
            if r==0: st.append((a,bp+1,s2+1,2*Q//3,w+'I'))
            continue
        if succ(s2,bp): res.append((a,bp,w)); continue
        if bp==17: ent.append((a,s2,w)); continue
        N=(pow(2,s2,P) if s2>=0 else pow(pow(2,-s2,P),-1,P))*XR+Q
        r=(N//3**bp)%3
        if r==1: continue
        if a<AMAX: st.append((a+1,bp,s2+1,2*Q-3**bp,w+'D'))
        if r==0: st.append((a,bp+1,s2+1,2*Q,w+'I'))
RH=int(sys.argv[4]) if len(sys.argv)>4 else 45
run(2,0,0,0,'DD'+'c0|')
run(1,0,-1,0,'ID'+'c0|')
for rho in range(1,RH+1):
    if 3<=AMAX: run(3,-rho,-rho+1,-1,'DDc%d|D'%rho)
    if 2<=AMAX: run(2,-rho,-rho,-1,'IDc%d|D'%rho)
res.sort(); ent.sort()
print('successes in determined phase:',len(res)); 
for r in res[:15]: print(r)
print('entries to random phase (bp=17):',len(ent))
for r in ent[:10]: print(r)
# validation on actual integers
import random
def apply(word,n,m):
    A=3**n*m; assert (A-1)%4==0
    x=(A-1)//4
    for ch in word:
        if ch=='D': x=2*x
        else:
            if (2*x-1)%3: return None
            x=(2*x-1)//3
    return x
def expand(w,n):
    head,rest=w.split('|'); pre=head[:2]; rho=int(head[3:])
    k=(n-rho) if pre=='DD' else (n-1-rho)
    return pre+'I'*k+rest
random.seed(1)
bad=0;tot=0
for n in (41,42,50,77):
    for _ in range(6):
        t=random.randrange(10**6)
        Xr=200+3**17*t
        m=(Xr*pow(2,-n,3**40))%3**40
        # need A=3^n m = 5 mod 8 -> adjust m by multiples of 3^40 (odd)
        while (3**n*m)%8!=5: m+=3**40
        X=2**n*m; assert X%3**17==200
        for (a,bp,w) in res[:200]:
            x=apply(expand(w,n),n,m); tot+=1
            if x is None or not (KD*(x+1) < KN*X): bad+=1
        for (a,s2,w) in ent[:200]:
            x=apply(expand(w,n),n,m); tot+=1
            if x is None: bad+=1
print('validation: applied',tot,'word instances, failures',bad)
