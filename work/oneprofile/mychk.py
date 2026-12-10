# independent replay on integers (t=0..3) + gate statistics; no code shared with verify.py
import sys
from fractions import Fraction
from collections import Counter
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def conn(x,y):  # x,y same T-orbit edge
    return T(x)==y or T(y)==x
rows=[l.split() for l in open(sys.argv[1])]
ng=0; above=0; gfree=0; mx=Fraction(0); dens_gate=Fraction(0); cls=Counter(); mass=Fraction(0); ratios=[]
aboveB_rows=0
for r,h,w in rows:
    r=int(r);h=int(h); mass+=Fraction(1,h)
    rowmax=Fraction(0); has=False
    for t in range(4):
        n=4*(r+h)+3+4*h*t; x=n
        for ch in w:
            if ch=='H': assert x%2==0; y=x//2; assert T(x)==y
            elif ch=='D': y=2*x; assert T(y)==x
            elif ch=='O': assert x%2==1; y=(3*x+1)//2; assert T(x)==y
            elif ch=='I': assert x%3==2; y=(2*x-1)//3; assert y%2==1 and T(y)==x
            elif ch=='A': assert x%2==1; y=4*x+1; assert T(T(T(y)))==T(x)
            elif ch=='J': assert x%8==5; y=(x-1)//4; assert y%2==1 and T(T(T(x)))==T(y)
            elif ch=='G': assert x%144==10; y=9*x-1; c=x
            elif ch=='R': assert x%9==8; c=(x+1)//9; assert c%144==10; y=c
            else: raise SystemExit('sym '+ch)
            if ch in 'GR':
                has=True
                if t==0: ng+=1
                rowmax=max(rowmax,Fraction(c,n))
            x=y
        assert 0<x<n,(r,h,w,t)
    if not has: gfree+=1
    else:
        ratios.append((rowmax,r,h))
        if rowmax>1: aboveB_rows+=1
    mx=max(mx,rowmax)
print('rows',len(rows),'mass',mass,'gates',ng,'gate-free rows',gfree,'rows with a gate at c>n',aboveB_rows,'max c/n (t<=3)',float(mx))
# density (in k) of rows by max c/n bucket
import math
b=Counter()
for rm,r,h in ratios:
    b[min(6,max(-1,math.floor(math.log10(rm))))]+=Fraction(1,h)
print('density of k by floor(log10 max c/n):',{k:float(v) for k,v in sorted(b.items())})
print('density gate-free:',float(sum(Fraction(1,int(h)) for r,h,w in rows if 'G' not in w and 'R' not in w)))
