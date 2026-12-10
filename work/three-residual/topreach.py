# Which rational centres give a helper H(n)=(N+2^s n)/3^d (or integer centre N+2^s 3^e n) with a label at the
# source's TOP grade and slope below the source slope?  Row 303 height a: top grade a+1, slope 2^a/3.
# ratio = slope(H)/slope(B) when a label of H sits at grade a+1.  Exact rationals via integer pairs.
import sys,pickle
from fractions import Fraction as F
T=int(sys.argv[1])
pairs=pickle.load(open('pairs_T%d.pkl'%T,'rb'))
def two_adic_mod(N,d,m):  return (N*pow(3**d,-1,m))%m
res=[]
for (N,d,t1,o1,t2,o2) in pairs:
    f1=o1-d; f2=o2+2-d
    if d>0 and (f1<0 or f2<0): continue
    # bottom 2-adic class of the centre (needs s>=5)
    x32=two_adic_mod(N,d,32)
    row = 224 if x32==4 else 303 if x32%16==11 else 314 if x32==18 else None
    if row is None: continue
    for which,(t,f) in (('lo',(t1,f1)),('up',(t2,f2))):
        # label grade g = s - t + 2f = a+1  => s = a+1+t-2f ; slope 2^s/3^d ; source 2^a/3
        ratio=F(3*2**(1+t),4**f*3**d) if 1+t>=0 else None
        # integer centres may add e>=0: slope *3^e, grade +2e: ratio*(3/4)^e -> can always go below 1; handled separately
        res.append((ratio,which,row,N,d,t1,o1,t2,o2))
res.sort()
print('centres with bottom class:',len(res)//2)
print('rational centres (d>0) with ratio<1:',sum(1 for r in res if r[0]<1 and r[4]>0))
for r in res[:40]: print(float(r[0]),r[1:])
