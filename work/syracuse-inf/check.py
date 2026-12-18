#!/usr/bin/env python3
# check.py -- Dingus136. Exact-rational replay (stdlib only) of the statements in the note.
#  (A) phi_k from Tao's definition (law of sum_{i<=k} 3^(i-1) 2^-(a_1+..+a_i) mod 3^k, a_i geometric(1/2)), by
#      enumerating a_i mod 2*3^(k-i) with exact folded-geometric weights, k <= 4;
#  (B) the T-form recurrence phi_k(c) = phi_k(2c)/2 + (3/2)[c=2 mod 3] phi_{k-1}((2c-1)/3), solved exactly (Fractions), k <= 7;
#      (A) and (B) must agree for k <= 4;
#  (C) doubling relations, the class-7 identity, the localisation of the minimum, the one-step bounds, mean Q = 1,
#      the transfer (bijection) lemma, the martingale property.
from fractions import Fraction as F
from itertools import product
import sys
def phi_def(k):
    M=3**k; out=[F(0)]*M
    mods=[2*3**(k-i) for i in range(1,k+1)]            # a_i matters mod 2*3^(k-i)
    def w(r,n): return F(1,2**r)/(1-F(1,2**n))          # P(a = r mod n), r in 1..n
    for word in product(*[range(1,n+1) for n in mods]):
        p=F(1); S=0; x=0
        for i,(a,n) in enumerate(zip(word,mods),start=1):
            p*=w(a,n); S+=a; x+=3**(i-1)*pow(pow(2,S,M),-1,M)
        out[x%M]+=p
    return [M*v for v in out]
def phi_rec(K):
    lev=[[F(1)]]
    for k in range(1,K+1):
        M=3**k; N=2*3**(k-1); prev=lev[-1]
        # along the x2 cycle x_j = 2^j: u_j = (u_{j+1} + psi_{j+1})/2 ; solve the cyclic system exactly
        xs=[pow(2,j,M) for j in range(N)]
        psi=[(3*prev[(x-1)//3] if x%3==1 else F(0)) for x in xs]
        # u_0 = sum_{i>=1} 2^-i psi_i (indices mod N) = (sum_{i=1..N} 2^-i psi_i)/(1-2^-N)
        u0=sum(F(1,2**i)*psi[i%N] for i in range(1,N+1))/(1-F(1,2**N))
        cur=[F(0)]*M; u=u0; cur[xs[0]]=u0
        for j in range(N-1,0,-1):           # u_j from u_{j+1}
            u=(u+psi[(j+1)%N])/2; cur[xs[j]]=u
        assert (cur[xs[1]]+psi[1])/2==u0
        lev.append(cur)
    return lev
K=int(sys.argv[1]) if len(sys.argv)>1 else 7
lev=phi_rec(K)
for k in range(1,5):
    assert phi_def(k)==lev[k], k
print("(A)=(B): definition agrees with the T-form recurrence exactly for k=1..4")
for k in range(2,K+1):
    M=3**k; p=lev[k]; pm=lev[k-1]; units=[c for c in range(M) if c%3]
    assert sum(p)==M                                   # total mass
    for c in range(3**(k-1)):                          # martingale
        assert p[c]+p[c+3**(k-1)]+p[c+2*3**(k-1)]==3*pm[c]
    for c in units:                                    # doubling relations
        if c%3==1 or c%9==5: assert p[2*c%M]==2*p[c]
    mn=min(p[c] for c in units); arg=[c for c in units if p[c]==mn]
    assert all(c%9==7 for c in arg)                    # minimum sits in class 7 mod 9
    m7=min(p[c] for c in units if c%9==7); m4=min(p[c] for c in units if c%9==4)
    if k>=3:
        pm7=min(pm[c] for c in range(3**(k-1)) if c%9==7)
        assert m4>=F(3,2)*pm7
        if k>=4: assert mn>=F(27,64)*pm7
        for c in units:                                # class-7 identity
            if c%9==7:
                y=(16*c-1)//3 % 3**(k-1)
                assert p[c]==F(3,16)*pm[y]+F(3,64)*pm[(4*y+1)%3**(k-1)]+F(1,64)*p[64*c%M]
    # transfer lemma: every class b mod 3^r is hit by p_a(c) for exactly one a in 1..2*3^r
    r=min(2,k-1)
    for c in units[:40]:
        seen=set()
        for a in range(1,2*3**r+1):
            z=pow(2,a,3**(r+1))*c % 3**(r+1)
            if z%3==1: seen.add((z-1)//3)
        assert len(seen)==3**r
    print("k=%d  min phi_k = %.9f at %s (exact rational, denominator %d digits)"%(k,float(mn),arg,len(str(mn.denominator))))
print("all checks passed (exact rationals)")
