import sys
from fractions import Fraction
def proj(x):
    seq=[x]; a=[]
    y=x
    while y!=1:
        z=3*y+1; k=(z&-z).bit_length()-1; z>>=k; a.append(k); seq.append(z); y=z
    h=len(a); best=None; bi=0; s=0
    for i in range(h):  # 0<=i<h
        sc=4*s-7*i
        if best is None or sc>=best: best=sc; bi=i
        s+=a[i]
    return seq[bi]
X=int(sys.argv[1]); v=int(sys.argv[2])
fib=[x for x in range(3,X+1,2) if proj(x)==v]
# cone words
cone=[]
def dfs(x,i,d):
    cone.append(x)
    r=x%3
    if r==0: return
    e=2 if r==1 else 1
    while True:
        if 4*(d+e)>=7*(i+1):
            y=((x<<e)-1)//3
            if y>X: break
            dfs(y,i+1,d+e)
        e+=2
dfs(v,0,0)
print(len(fib),len(set(cone)), sorted(set(fib)-set(cone))[:20], sorted(set(cone)-set(fib))[:20])
