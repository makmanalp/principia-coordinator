# Replay of the shell normal form (erichou n-efe552b8e5) on row 224 height 6, and where the open set sits.
import sys, random, collections
from fractions import Fraction
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def it(x,j):
    for _ in range(j): x=T(x)
    return x
def v2(x): return (x&-x).bit_length()-1
random.seed(5); bad=0; N=0
for _ in range(20000):
    t=random.getrandbits(random.choice([8,20,60,200])); n=11+18*t; B=20+256*n; assert B==2836+4608*t
    x=81*n+7; V=v2(x); w=x>>V; b2=4+48*n; U=9*B-1
    assert b2%288==244 and b2<B and b2%9==1
    assert it(b2,4)==it(B,8)==1+9*n
    assert it(9*b2-1,4+V)==3**(V+1)*w-1
    assert it(U,8+V)==3**V*w-1
    z=3**V*w
    if z%4==1:   # N_{V-1} ~ N_V : T^2 of both equal
        assert it(3**(V-1)*w-1,2)==it(3**V*w-1,2)
    else:
        assert it(3**V*w-1,2)==it(3**(V+1)*w-1,2)
    N+=1
print("shell normal form replayed on",N,"cofactors, 0 failures")
H=6; a0=9; r0=2836
for f in sys.argv[1:]:
    sh=collections.Counter(); tot=Fraction(0)
    for l in open(f):
        if not l.startswith('OPEN'): continue
        a,r=int(l.split()[1]),int(l.split()[2]); n=(r-20)>>8; per=(1<<a)*9>>8
        x=81*n+7; V=v2(x); m=Fraction(1,1<<(a-a0)); tot+=m
        if v2(81*per)<=V+1: sh['mixed']+=m; continue
        w=x>>V; sh[(V,'z=1 mod 4' if (3**V*w)%4==1 else 'z=3 mod 4')]+=m
    print(f, "open measure",float(tot), {str(k):str(v) for k,v in sorted(sh.items(),key=str)})
