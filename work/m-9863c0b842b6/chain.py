"""Tower cells of (2;1,4): 243k+17 = 2^h w (w odd), h = 3+2n+e, e in {0,1}, B = 10+144k.
Exits (clock counted from B and 9B-1 simultaneously):
  e=0: clock 7+2n: X = 3^n w + 1,        Y = 3^(5+2n) w - 1 = 3^(n+5) X - (3^(n+5)+1)
  e=1: clock 8+2n: X = 3^(n+1) w + 2,    Y = 3^(6+2n) w - 1 = 3^(n+5) X - (2*3^(n+5)+1)
Relation chain  3^delta * Y = 3^alpha * X + c, driven by the parity of X."""
import sys, random
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def exits(n,e,w):
    h=3+2*n+e
    assert (2**h*w-17)%243==0
    k=(2**h*w-17)//243; B=10+144*k
    x=B;y=9*B-1
    cl=7+2*n+e
    for _ in range(cl): x=T(x);y=T(y)
    return B,x,y
def step(s,c,xodd):
    # s=alpha-delta ; a=3^max(s,0), d=3^max(-s,0)
    a=3**max(s,0); d=3**max(-s,0)
    yodd=(c + (1 if xodd else 0))&1   # y = x + c mod 2 (a,d odd)
    mx,u=(3,1) if xodd else (1,0)
    my,v=(3,1) if yodd else (1,0)
    c2=c*mx*my - a*my*u + d*mx*v
    assert c2%2==0
    c2//=2
    s2=s+(1 if yodd else 0)-(1 if xodd else 0)
    if xodd and yodd:
        assert c2%3==0; c2//=3
    elif xodd and s>=1: # a'=a, d'=3d -> cancel 3 if a divisible by 3
        assert c2%3==0; c2//=3
    elif yodd and s<=-1:
        assert c2%3==0; c2//=3
    return s2,c2
def init(n,e):
    s0=n+5
    if e==0: return s0,-(3**s0+1),0
    return s0,-(2*3**s0+1),1
if __name__=='__main__':
    # test exits and chain against true orbits
    random.seed(1)
    for n in range(0,9):
        for e in (0,1):
            h=3+2*n+e
            w0=(17*pow(2**h,-1,243))%243
            for _ in range(20):
                w=w0+243*random.getrandbits(60)
                if w%2==0: w+=243
                B,x,y=exits(n,e,w)
                if e==0: assert x==3**n*w+1 and y==3**(5+2*n)*w-1,(n,e)
                else: assert x==3**(n+1)*w+2 and y==3**(6+2*n)*w-1,(n,e,x,y)
                s,c,f=init(n,e)
                assert 3**max(-s,0)*y==3**max(s,0)*x+c
                assert x%2==f
                for j in range(150):
                    s,c=step(s,c,x%2); x=T(x); y=T(y)
                    assert 3**max(-s,0)*y==3**max(s,0)*x+c
    print('exits and chain OK')
