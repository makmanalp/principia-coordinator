"""Integer/rational replay for four-block-barrier.md. Python 3.10+, no packages.
It certifies the finite block exponent. It does not prove the asymptotic inputs.
"""
import json
from fractions import Fraction as F
from pathlib import Path
from collections import Counter

B = 8
X, Y = F(14731, 10000), F(193871, 100000)
Z = F(93849, 100000)
OUT = Path(__file__).resolve().parents[1] / "results/theta-geometry/four-block-barrier.json"


def T(n):
    return (3*n+1)//2 if n % 2 else n//2


def parity(n, length):
    w=[]
    for _ in range(length):
        w.append(n%2)
        n=T(n)
    return w


def numerator(w):
    v=0
    for i,bit in enumerate(w):
        if bit:
            v=3*v+(1<<i)
    return v


def shapes():
    totals=Counter()
    for d in range(1,14):
        N=1<<d
        for x in range(N):
            w=parity(x,d)
            P=numerator(w)
            c=sum(w)
            assert (-P*pow(3,-c,N))%N == x
            heights=[(1<<t)*3**sum(w[t:]) for t in range(d+1)]
            assert max(heights)>=N and P<d*max(heights)
            totals['words']+=1
            if d%4: continue
            b=d//4
            total=0
            p=0
            for j in range(4):
                z=w[j*b:(j+1)*b]
                p+=sum(z)
                total-=numerator(z)*(1<<(j*b))*pow(3,-p,N)
            assert total%N == x
            totals['four_blocks']+=1
    return dict(totals)


def block_energy(z):
    # Multiply each weight by denominator**B and convolve on the additive group.
    n=1<<B
    u,v=z.numerator,z.denominator
    weights=[]
    for j in range(n):
        b=sum(parity(j,B))
        weights.append(u**b*v**(B-b))
    assert sum(weights)==(u+v)**B
    conv=[sum(weights[i]*weights[(j-i)%n] for i in range(n)) for j in range(n)]
    assert sum(conv)==sum(weights)**2
    energy=F(sum(t*t for t in conv), v**(4*B))
    # Independent autocorrelation formula and a few odd coefficients.
    corr=[sum(weights[i]*weights[(j+i)%n] for i in range(n)) for j in range(n)]
    assert sum(t*t for t in corr)==energy*v**(4*B)
    for k in (1,3,5,9,17,123,255):
        assert sum(t*corr[(i*k)%n] for i,t in enumerate(corr))<=energy*v**(4*B)
    return energy


def log_interval(x):
    # log(x) by the atanh series for x=2**s*y, 1 <= y < 2.
    assert x>=1
    s=x.numerator.bit_length()-x.denominator.bit_length()
    if x<1<<s:
        s-=1
    y=x/(1<<s)
    assert 1<=y<2

    def near(a):
        u=F(a-1,a+1)
        assert 0<=u<=F(1,3)
        m=18
        v=sum(2*u**(2*j+1)/(2*j+1) for j in range(m))
        err=2*u**(2*m+1)/((2*m+1)*(1-u*u))
        return v,v+err
    l,h=near(y)
    nl,nh=near(F(2))
    # outward rational rounding to keep nested interval computations small
    return (int((l+s*nl)*10**16)*F(1,10**16),
            (int((h+s*nh)*10**16)+1)*F(1,10**16))


def report(a,b):
    assert a<=b
    m=10**10
    return [f"{int(t)//m}.{int(t)%m:010d}" for t in (a*m,b*m+1)]


def certify():
    assert Y**4>3*X**4 and X>1
    ex,ey=block_energy(X),block_energy(Y)
    # M = max(2 E(X)**(1/B), E(Y)**(1/B)).
    mb=max(2**B*ex,ey)
    l2,h2=log_interval(F(2))
    l3,h3=log_interval(F(3))
    lm,hm=log_interval(mb)
    lx,hx=log_interval(X)
    lo=(lm/(B*h2)-4*hx/l3-1)/3
    hi=(hm/(B*l2)-4*lx/h3-1)/3
    assert hi<Z and hi+F(1,10**6)<Z
    assert 1+hx/l3<F(136,100)
    assert Z<F(9385,10000)
    return dict(block=B,x=str(X),y=str(Y),energy_x=str(ex),energy_y=str(ey),
                y4_minus_3x4=str(Y**4-3*X**4),max_branch=("prefix" if mb==2**B*ex else "suffix"),
                z_interval=report(lo,hi),z_upper=str(Z),barrier_cost=report(1+lx/h3,1+hx/l3),
                meaning="The interval bounds only the limiting exponent from the fixed block factors. The proof absorbs the asymptotic losses separately.")


if __name__=="__main__":
    result={"constants":certify(),"identities":shapes(),
            "scope":"Finite checks only. The p-adic Subspace Theorem and the large sieve are external inputs. No Collatz conclusion."}
    text=json.dumps(result,indent=2)+"\n"
    OUT.parent.mkdir(parents=True,exist_ok=True)
    OUT.write_text(text,encoding="utf8")
    print(text,end="")
