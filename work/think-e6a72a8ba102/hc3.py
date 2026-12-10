# (c) Pointwise test on the cell h=96, j>=18, 243|k: first N members.
import sys
from math import log2
K=196609
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def v2(x): return (x&-x).bit_length()-1
N=int(sys.argv[1])
m2=2**18; m3=3**10
w2=(-pow(3,-98,m2))%m2
w3=(17*pow(2,-96,m3))%m3
# CRT
w0=(w2+m2*(((w3-w2)*pow(m2,-1,m3))%m3))
M104=2**104; M264=2**264; t90=pow(3,90,M264)
hits=[];maxp=0;ratios=[];notlive=0;maxclock=0;minr=9;bandret=0
first=None
for s in range(N):
    w=w0+m2*m3*s
    f=w<<96; assert f%m3==17 and w%2==1
    k=(f-17)//243; assert k%243==0
    j=v2(3**98*w+1); assert j>=18
    B=10+144*k; n=4*B-1; bl=n.bit_length()
    if first is None: first=(k,bl,j)
    x=n; i=0; lim=B//K; lv=True
    while x>lim:
        x=T(x); i+=1
        if i<=bl and x<n: lv=False
        if x&0x7FFFF==0x7FFFF and (x+1)%9==0:
            F=(x+1)//9; p=v2(F); u=F>>p
            if x>n//8: maxp=max(maxp,p)
            if p>=19 and ((pow(3,p-19,M104)*u)%M104==8571 or (pow(3,p-19,M264)*u)%M264==t90):
                hits.append((s,i,p))
    notlive+= (not lv)
    ratios.append(i/bl); maxclock=max(maxclock,i)
ratios.sort()
print("first member: k=",first[0],"bits(n)=",first[1],"j=",first[2])
print("members tested",N,"; not E-live:",notlive,"; receiver hits:",hits)
print("largest p=v2(F) seen at any orbit point x=9F-1 (x>n/8):",maxp)
print("own clock (first time T^i(n) <= B/196609) / bits(n): min %.2f median %.2f max %.2f ; max clock %d"%(ratios[0],ratios[len(ratios)//2],ratios[-1],maxclock))
