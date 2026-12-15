# probe.py -- why is (X,Y) = (85,113) never seen on Eminus?  3x+1, L=128.
import sys
L=128
def run(n):
    orb=[n]
    while n!=1:
        n = n//2 if n%2==0 else (3*n+1)//2; orb.append(n)
    return orb
def ps(orb):
    for i,v in enumerate(orb):
        if v<L: return i,v
from collections import Counter
for k in (12,14,16,18):
    cnt=Counter(); ex={}
    for t in range(2**k,2**(k+1)):
        ox=run(27*t+1); oy=run(81*t+2)
        i,X=ps(ox); j,Y=ps(oy)
        h=-1; neg=True; hs=[]
        for s in range(max(i,j)+3):
            if s<len(ox)-1 and s<len(oy)-1:
                h+= (ox[s]%2)-(oy[s]%2)
                if s<k and h>-1: neg=False
            hs.append(h)
        key=(X,Y)
        if key in ((85,113),(67,89),(113,85),(89,67)):
            cnt[(key,neg)]+=1
            if (key,neg) not in ex: ex[(key,neg)]=(t,i,j,hs[min(i,len(hs)-1)],hs[min(j,len(hs)-1)])
    print(k,dict(cnt)); print('   ex',ex)
