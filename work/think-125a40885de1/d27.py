import sys
T=lambda x: x//2 if x%2==0 else (3*x+1)//2
def j_of(x, cap=200):
    y=x
    for j in range(0,cap):
        if y%27==20: return j,'hit'
        if j>0 and y<x: return j,'desc'
        y=T(y)
    return None,None
N=int(sys.argv[1])
from collections import Counter
mx=Counter(); worst={}
for x in range(2,N):
    if x%3==0: continue
    j,k=j_of(x)
    mx[j]+=1
    if j not in worst: worst[j]=x
print(sorted(mx.items())); print(worst)
# also check full statement: never hits 20 => reaches 1 trivially true for x<N (all reach 1). check which x never hit 20 before reaching 1
cnt=0
for x in range(1,N):
    y=x; h=False
    while y!=1:
        if y%27==20: h=True;break
        y=T(y)
    if not h: cnt+=1
print('reach 1 without hitting 20:',cnt)
