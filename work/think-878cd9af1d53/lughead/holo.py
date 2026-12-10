# sigma(n) = (#even shortcut steps) - (#odd shortcut steps) on the way to 1 (well defined: cycle 1->2->1 adds 0)
from math import gcd
from functools import lru_cache
import sys
def sig(n):
    e=o=0
    while n!=1:
        if n&1: n=(3*n+1)//2; o+=1
        else: n//=2; e+=1
    return e-o
def g(C): return 4+sig(C)-sig(9*C-1)
K=int(sys.argv[1]) if len(sys.argv)>1 else 20000
from collections import Counter
dl0=0; dl=0; cnt=Counter()
vals={}
for k in range(K):
    B=10+144*k; f=17+243*k; h=(f&-f).bit_length()-1
    x=g(B); vals[k]=x
    if k%2==0: dl0=gcd(dl0,x)
    if h in (0,2): dl=gcd(dl,x)
    cnt[(h if h<6 else 6, x%4)]+=1
print('gcd over Low0 (k even):',dl0,' over Low (h in 0,2):',dl)
print('first g:',[vals[k] for k in range(16)])
for key in sorted(cnt): print(key,cnt[key])
