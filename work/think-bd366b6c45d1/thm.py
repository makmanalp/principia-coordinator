import sys,random
sys.path.insert(0,"<repo>/work/think-bd366b6c45d1")
from nat2 import *
q=25;x0=336459935;y0=431641847;j0=(x0-2)//27;a0=(y0-2)//27
sb,ss,pb,ps=rays[3447]
M=ps//144  # 39366 = 2*3^9
cls=[s for s in range(M) if (10+144*(j0+2**q*s)-pb)%ps==0]
print('ray3447',rays[3447],'s classes mod',M,':',cls)
s1=cls[0]
def data(s):
    j=j0+2**q*s;a=a0+3**16*s;c=10+144*j;B=10+144*a
    t=(c-pb)//ps; sig=sb+ss*t
    return j,a,c,B,sig
# uniform checks on many s in class
import math
worst=None
for trial in range(400):
    u=trial if trial<200 else random.getrandbits(random.choice([20,60,200,800]))
    s=s1+M*u
    j,a,c,B,sig=data(s)
    assert c<B and j<a
    assert it(c,29)==it(9*B-1,4)==152+2187*a and it(9*c-1,29)==it(B,4)==2+27*a
    assert it(sig,10)==it(c,4) and it(sig,35)==it(4*B-1,6)
    orb=[sig]
    for k in range(35): orb.append(T(orb[-1]))
    assert min(orb)>=sig, (s,)
    assert sig<4*B-1
    m=min(o/sig for o in orb[1:]); worst=m if worst is None else min(worst,m)
    # parity word of sig over 35 steps constant
    w=tuple(o%2 for o in orb[:35])
    if trial==0: w0=w
    assert w==w0
print('all uniform checks pass; min T^k(sig)/sig over 1<=k<=35 =',worst,' sig/(4B-1)~',sig/(4*B-1))
print('a class: a ≡',(a0+3**16*s1)%(M*3**16),'mod',M*3**16,'= 2*3^25:',M*3**16==2*3**25)
# n=4B-1 forced low bits
j,a,c,B,sig=data(s1); n=4*B-1
print('n mod 128 =',n%128, 'a parity',a%2, 'B(s1)=',B,'c=',c)
