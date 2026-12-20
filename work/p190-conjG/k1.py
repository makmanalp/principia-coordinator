from fractions import Fraction as Fr
gs=[Fr(1,1000),Fr(1,50),Fr(1,7),Fr(1,3),Fr(1,2),Fr(2,3),Fr(9,10),Fr(1),Fr(3,2),Fr(19,10),Fr(2),Fr(21,10),Fr(3),Fr(5),Fr(37,10),Fr(10)]
N=9
bad={}
for g in gs:
 for a in range(N):
  for b in range(N):
   for c in range(N):
    for d in range(N):
     al,be,ka,de=[Fr(1,2**t) for t in (a,b,c,d)]
     # B1 case: h=b+d, need g=h-1>=0 -> b+d>=1 ; r=a+c+1
     if b+d<1: continue
     r=a+c+1; gg=b+d-1
     if not g*(2**gg-1)>=2*(1-Fr(1,2**r)): continue
     t1=(3*be*de*g*ka-3*be*de*g+6*be*de*ka-6*be*de-3*de*g*ka+2*de*g-2*de*ka+4*de+g-2)
     t0=(3*be*de*g*ka-6*be*de*g+6*be*de*ka-12*be*de-3*de*g*ka+2*de*g-2*de*ka+4*de+2*g)
     key=(g<=2)
     if t1<0 and t0<0: print("BOTH FAIL",g,a,b,c,d)
     if g<2 and t0<0: bad.setdefault('t0 fails g<2',[]).append((g,a,b,c,d))
     if g>=2 and t1<0: bad.setdefault('t1 fails g>=2',[]).append((g,a,b,c,d))
for k,v in bad.items(): print(k,len(v),v[:5])
print("---")
from collections import Counter
c0=Counter();c1=Counter()
for g in gs:
 for a in range(N):
  for b in range(N):
   for c in range(N):
    for d in range(N):
     al,be,ka,de=[Fr(1,2**t) for t in (a,b,c,d)]
     if b+d<1: continue
     r=a+c+1; gg=b+d-1
     if not g*(2**gg-1)>=2*(1-Fr(1,2**r)): continue
     t1=(3*be*de*g*ka-3*be*de*g+6*be*de*ka-6*be*de-3*de*g*ka+2*de*g-2*de*ka+4*de+g-2)
     t0=(3*be*de*g*ka-6*be*de*g+6*be*de*ka-12*be*de-3*de*g*ka+2*de*g-2*de*ka+4*de+2*g)
     if t0<0: c0[(c==0, b==0, d==0)]+=1
     if t1<0: c1[(c==0,b==0,d==0)]+=1
print("t0 fails by (c0,b0,d0)",c0); print("t1 fails",c1)
