"""Exhaustive two-level 3x+d cycle census by cycle equation (Duet Fugue, stdlib).
Words: t_i = floor(i S/K) - h_i, h_0 = 0, h_i in {0,1}; x_0 = d*N/M, M = 2^S - 3^K > 0.
No bound on x. Lists primitive cycles (gcd(x,d)=1), K>=3, gcd(S,K)=1, d odd, 3∤d, d<=DMAX."""
import sys
from math import gcd
DMAX=int(sys.argv[1]); KMAX=int(sys.argv[2]); SMULT=int(sys.argv[3])
ds=[d for d in range(1,DMAX+1,2) if d%3]
def step(x,d):
    y=3*x+d; e=(y&-y).bit_length()-1; return y>>e,e
found={}
for K in range(3,KMAX+1):
    S=K
    while 2**S<=3**K: S+=1
    for S in range(S,SMULT*K+1):
        if gcd(S,K)!=1: continue
        M=2**S-3**K
        base=[i*S//K for i in range(K)]
        for mask in range(2**(K-1)):
            h=[0]+[(mask>>j)&1 for j in range(K-1)]
            t=[base[i]-h[i] for i in range(K)]+[S]
            if any(t[i+1]-t[i]<1 for i in range(K)): continue
            N=sum(3**(K-1-i)*2**t[i] for i in range(K))
            g=M//gcd(M,N)
            for d in ds:
                if d%g: continue
                x0=d*N//M
                if x0<1 or x0%2==0 or gcd(x0,d)!=1: continue
                xs=[x0]; ok=True; x=x0
                for i in range(K):
                    y,e=step(x,d)
                    if e!=t[i+1]-t[i]: ok=False;break
                    x=y; xs.append(x)
                if not ok or x!=x0: continue
                key=(d,min(xs))
                found[key]=(K,S,sum(h))
for (d,m),(K,S,hs) in sorted(found.items()):
    print(d,K,S,m,"h_sum",hs)
