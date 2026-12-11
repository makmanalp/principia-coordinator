# exact density of (source classes) ∩ (2^17 stopping-sieve survivors) [∩ 3^10 preimage survivors], and merge J=14 at M0
import sys,collections
from fractions import Fraction
from sieve import *
S17=surv2(17); K10=kill3(10,16)
coarse=bytearray(M0); fine=collections.defaultdict(list)
for r,ss in classes:
    if M0%ss==0: setcls(coarse,r,ss)
    else: fine[r%M0].append((r,ss))
N=2**6*3**5   # lifts of a cell to modulus 2^17*3^10
tot=0; tot3=0; totsrc=0
inv=None
for rho in set(list(fine))|set(x for x in range(M0) if coarse[x]):
    a=bytearray(N)
    if coarse[rho]: a=bytearray(b'\x01'*N)
    else:
        for r,ss in fine[rho]: setcls(a,((r-rho)//M0)%(ss//M0),ss//M0)
    for u in range(N):
        if a[u]:
            x=rho+M0*u; totsrc+=1
            if S17[x%2**17]:
                tot+=1
                if not K10[x%3**10]: tot3+=1
Lf=M0*N
print('check src density',Fraction(totsrc,Lf),float(Fraction(totsrc,Lf)))
print('src ∩ Stop17 =',Fraction(tot,Lf),'= %.8f'%(tot/Lf))
print('src ∩ Stop17 ∩ Pre3^10 =',Fraction(tot3,Lf),'= %.8f'%(tot3/Lf))
print('classical Stop17 x Pre3^10 = %.8f ; Stop17 = %.8f'%(sum(S17)/2**17*(1-sum(K10)/3**10),sum(S17)/2**17))
print('fraction of classical (Stop17 x Pre3^10) survivors that are sources: %.4f'%((tot3/Lf)/(sum(S17)/2**17*(1-sum(K10)/3**10))))
rows=[merge_row(r,11,5,14) for r in range(2048)]
G=bytearray(0 if rows[x%2048][x%243] else 1 for x in range(M0))
print('merge J=14 at 2^11 3^5 survivors',sum(G),sum(G)/M0)
open('merge14.bin','wb').write(G)
