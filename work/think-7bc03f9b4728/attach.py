# shallow attachments to the windows of B_q: which centres M allow a parent c = 10 mod 16, c < B ?
from fractions import Fraction as Fr
import math
def step(m): return m//2 if m%2==0 else (3*m-1)//2
CYC17=[55,82,41,61,91,136,68,34,17,25,37]   # magnitudes of the offset orbit of U, clock j0 = index
beta=[0]; 
for m in CYC17[:-1]: beta.append(beta[-1]+(m%2))
pos={m:i for i,m in enumerate(CYC17)}
LIM=4*10**6
R=Fr(3**7,2**11)
low=[];up=[];m8=[]
maxsteps=0
for M in range(1,LIM):
    r16=M%16
    if r16 not in (6,7): continue
    m=M;k=0;b=0; hit8=None
    while m!=1 and m not in pos and m not in (5,7,10):
        if m==8 and hit8 is None: hit8=(k,b)
        if m%2: b+=1
        m=step(m);k+=1
        if k>100000: print("long",M);break
    maxsteps=max(maxsteps,k)
    z=k-b
    if m==1:
        # lower window: c=y needs 2^(z-3)(3/2)^e<1 ; 9c-1=y needs <9 ; e>=0  (minimum at e=0)
        lim=1 if r16==6 else 9
        if Fr(2**z,8)<lim: low.append((M,r16,k,b,z))
        if hit8:
            k8,b8=hit8; r=Fr(2**k8,3**b8)
            if r<lim: m8.append((M,r16,k8,b8,float(r)))
    elif m in pos:
        j0=pos[m];b0=beta[j0]
        w=max(0,-((-(b-b0-2))//7))   # smallest w with e+2=b0+2-b+7w>=0
        F=Fr(2**k,2**j0)*Fr(3**b0,3**b)*R**w   # = 2^(a-D) 3^e ; y = 9*2^a*3^e*v - M
        lim=Fr(1,9) if r16==6 else 1
        if F<lim: up.append((M,r16,k,b,j0,w,float(F)))
print("scanned M<",LIM,"max steps",maxsteps)
print("lower-window centres (M,M%16,steps,odds,evens):",low)
print("-8 centre (ancestors of B) with r below limit:",m8)
print("upper-window centres:",up)
