import sys
from fractions import Fraction as Fr
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def info(x):
    seen={};n=o=0
    while x not in seen:
        seen[x]=(n,o); o+=x%2; x=T(x); n+=1
    n0,o0=seen[x]; cyc=[y for y,(i,_) in seen.items() if i>=n0]
    return min(cyc,key=abs),(n-n0,o-o0),n0
def merge(B):
    a=info(B);b=info(9*B-1)
    x,y=B,9*B-1
    for t in range(max(a[2],b[2])+a[1][0]*b[1][0]+2):
        if x==y: return None
        x,y=T(x),T(y)
    return a[0],b[0]
for name,f,rng in (('even',lambda m:-2*m,60),('7mod8',lambda m:7-8*m,40)):
    out=[]
    for m in range(1,rng+1):
        h=f(m); r=merge(82+288*h)
        if r: out.append((h,r))
    print(name,len(out),'of',rng,out)
