import random, math
from collections import Counter
def T(x): return x>>1 if x&1==0 else (3*x+1)>>1
# 1. exhaustive: X_0 (value test) vs coefficient test 3^a > 2^j for all j<=L
for L in range(3,23):
    diff=0; cnt=0; slack=0
    for n in range(1<<(L-1),1<<L):
        x=n;a=0;val=True;coef=True
        for j in range(1,L+1):
            a+=x&1; x=T(x)
            if x<n: val=False
            if 3**a < 2**j: coef=False
            if not val and not coef: break
        if val!=coef: diff+=1
        if val: cnt+=1
    print(L,cnt,"mismatch",diff, "log2(cnt)/L",round(math.log2(cnt)/L,3) if cnt else None)
