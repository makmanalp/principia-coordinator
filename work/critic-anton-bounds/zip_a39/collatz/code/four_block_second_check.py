"""Alternate check of the two cyclic energies, with python-flint and inverse branches."""
import json
from pathlib import Path
out=Path(__file__).resolve().parents[1] / "results" / "theta-geometry"
from flint import arb,ctx,fmpz_poly
from fractions import Fraction as F
from itertools import product
ctx.prec=196
def start(w):
    a=0
    for i,e in enumerate(reversed(w),1):
        a= (2*a-1)*pow(3,-1,1<<i)%(1<<i) if e else 2*a%(1<<i)
    return a
def data(z):
    v=[0]*256
    for w in product((0,1),repeat=8):
        s=start(w)
        assert v[s]==0
        v[s]=z.numerator**sum(w)*z.denominator**(8-sum(w))
    p=fmpz_poly(v)**2
    return F(sum(int(p[i]+p[i+256])**2 for i in range(256)),z.denominator**32)
Z=[F('1.4731'),F('1.93871')]
E=list(map(data,Z))
q=json.loads((out/'four-block-barrier.json').read_text())
assert all(e==F(q["constants"]["energy_"+i]) for e,i in zip(E,"xy"))
def A(x):return arb(x.numerator)/x.denominator
m=[2*A(E[0]).root(8),A(E[1]).root(8)]
assert m[0]<m[1]
X,Y=map(A,Z)
assert Y**4>3*X**4
z=(m[1].log()/arb(2).log()-4*X.log()/arb(3).log()-1)/3
print('direct inverse recursion + FLINT',z,'cost',1+X.log()/arb(3).log())
assert z<arb('0.93849')
# Check the 4-group input reconstruction from actual starts shifted by arbitrary multiples.
def numer(w):return sum(a*(1<<i)*3**sum(w[i+1:]) for i,a in enumerate(w))
import random
rng=random.Random(104729)
for _ in range(1000):
 L=rng.randrange(1,70)
 n=rng.getrandbits(10*L)
 t=n;w=[]
 for j in range(4*L):
  w.append(t%2);t=(3*t+1)//2 if t%2 else t//2
 assert start(w)==n%(1<<(4*L))
 v=0
 for i in range(4):
  o=i*L; b=sum(w[:o+L])
  v+=-numer(w[o:o+L])*pow(3,-b,1<<(4*L-o))*(1<<o)
 assert (n-v)%(1<<(4*L))==0 
print('1000 shifted four-block words verified, lengths up to 276')
