import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from math import gcd
from phys import rays
def T(x): return x//2 if x%2==0 else (3*x+1)//2
a,M=10,32
L=[]
for idx,(sb,ss,pb,ps) in enumerate(rays):
    if idx==0: continue
    m=ps//144; r=(pb-10)//144%m
    if (r-a)%gcd(m,M)==0: L.append((idx,r,m))
print("rays other than 0 meeting k=10 mod 32:",len(L), sorted(set((m) for i,r,m in L))[:20])
print([ (i,r,m) for i,r,m in L][:10])
# identity check on the class: n=4B-1, B=10+144k, k=10+32t
for t in list(range(0,2000))+[10**30+7,3**200]:
    k=10+32*t; B=10+144*k; n=4*B-1; x=n; orb=[n]
    for _ in range(11): x=T(x); orb.append(x)
    assert min(orb)==n
    y=4129+13122*t
    assert 0<y<n and T(y)==x, t
print("identity T(y)=T^11(4B-1), y=4129+13122t < 4B-1, no drop in 11 steps: OK")
