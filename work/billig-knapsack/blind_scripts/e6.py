# E6: (i) L1 Fourier certificate ratio; (ii) occupancy of N mod D in the sparse regime vs Poisson
import math, cmath, sys
from itertools import combinations
from collections import Counter
def occ(k,m):
    D=abs(2**k-3**m); p3=[3**(m-1-i) for i in range(m)]; c=Counter()
    for rest in combinations(range(1,k),m-1):
        N=p3[0]
        for i,a in enumerate(rest,1): N+=p3[i]<<a
        c[N%D]+=1
    return D,c
for (k,m) in [(13,8),(16,10)]:
    D,c=occ(k,m); C=sum(c.values())
    items=list(c.items())
    tw=2*math.pi/D
    cosT=[math.cos(tw*j) for j in range(D)]; sinT=[math.sin(tw*j) for j in range(D)]
    l1=0; mx=0; l2=0
    for t in range(1,D):
        re=im=0.0
        for r,n in items:
            j=(r*t)%D; re+=n*cosT[j]; im+=n*sinT[j]
        a=math.hypot(re,im); l1+=a; l2+=a*a; mx=max(mx,a)
    P=sum(n*n for n in c.values())
    print("k=%d m=%d D=%d C=%d: zero hit=%d ; sum_{t!=0}|S(t)| = %.1f = %.2f x (D-C) ; max|S|/C=%.3f ; rms|S|/sqrt(C)=%.3f ; Parseval check %.1f vs %d"%(
        k,m,D,C,c[0],l1,l1/(D-C),mx/C,math.sqrt(l2/(D-1))/math.sqrt(C),l2,D*P-C*C))
for (k,m) in [(27,17),(24,15),(19,12),(22,14)]:
    D,c=occ(k,m); C=sum(c.values()); lam=C/D
    hist=Counter(c.values()); hist[0]=D-len(c)
    print("k=%d m=%d D=%d C=%d lam=%.4f zero-occupancy=%d (multiple of m=%d? %s)"%(k,m,D,C,lam,c[0],m,c[0]%m==0))
    for j in range(0,8):
        print("   occ=%d: observed %d  Poisson %.1f"%(j,hist.get(j,0),D*math.exp(-lam)*lam**j/math.factorial(j)))
