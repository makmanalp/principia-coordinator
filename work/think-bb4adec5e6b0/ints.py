# exact rational test: positive integers A = 5 mod 8; is U-orbit of A synchronously merged with that of A/3^k?
from fractions import Fraction as Fr
def U(u):
    return 3*u/2 if u.numerator%2==0 else (u+1)/2
def merge(A,k,cap=20000):
    u=Fr(A); v=Fr(A,3**k)
    for t in range(cap):
        if u==v: return t
        if u in (2,3) and v in (2,3): return None   # opposite phase in the cycle {2,3}: never merge
        if (u==1) != (v==1) and (u==1 or v==1) and v.denominator==1 and u.denominator==1 and (u in(1,2,3) and v in (1,2,3)): return None
        u=U(u); v=U(v)
    return 'cap'
import sys
unserved=[]; firstk={}
for A in range(5,4000,8):
    res=[(k,merge(A,k)) for k in [7]+list(range(8,41,2))]
    good=[(k,t) for k,t in res if isinstance(t,int)]
    if any(t=='cap' for k,t in res): print('cap hit',A)
    if not good: unserved.append(A)
    else: firstk[A]=min(good,key=lambda z:z[1])
print('A=5 mod 8, A<4000: count',len(range(5,4000,8)),'unserved with k<=41:',unserved)
print('examples',[(A,firstk[A]) for A in (5,13,21,29,37,101,1001+4)if A in firstk])
import collections
print('share of k in 7..41 that serve, avg:',)
