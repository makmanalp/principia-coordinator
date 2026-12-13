#!/usr/bin/env python3
"""Relation automaton for the pair (y, z=9y-1) under the shortcut map T.
State (m, d, sw): big = 3^m * small + d, where (small,big)=(y,z) if sw==0 else (z,y).
Reading the parity bit of y gives the next state. Merge state: (0,0,0).
Stdlib only, exact integers."""
import sys
from fractions import Fraction

def T(n): return n//2 if n%2==0 else (3*n+1)//2

START=(2,-1,0)
MERGE=(0,0,0)

def canon(m,d,sw):
    if m==0 and sw==1: return (0,-d,0)
    return (m,d,sw)

def step(state, ybit):
    """ybit = parity of y (0 even, 1 odd). returns next state."""
    m,d,sw=state
    if state==MERGE: return MERGE
    # parity of small
    if sw==0: s=ybit
    else:
        # small=z, big=y ; y = 3^m z + d  => z parity = ybit xor (d&1)
        s=ybit ^ (d&1)
    if d%2==0:
        if s==0: return canon(m,d//2,sw)
        return canon(m,(3*d+1-3**m)//2,sw)
    else:
        if s==0: return canon(m+1,(3*d+1)//2,sw)
        if m>=1: return canon(m-1,(d-3**(m-1))//2,sw)
        return canon(1,(1-3*d)//2,1-sw)

def holds(state,y,z):
    m,d,sw=state
    small,big=(y,z) if sw==0 else (z,y)
    return big==3**m*small+d

def selftest(N=20000,K=60):
    for y in range(1,N):
        z=9*y-1; st=START
        a,b=y,z
        for k in range(K):
            assert holds(st,a,b),(y,k,st,a,b)
            st=step(st,a&1)
            a,b=T(a),T(b)
        assert holds(st,a,b)
    # big y
    import random
    rnd=random.Random(1)
    for _ in range(3000):
        y=rnd.getrandbits(300)+1; z=9*y-1; st=START; a,b=y,z
        for k in range(250):
            assert holds(st,a,b)
            st=step(st,a&1); a,b=T(a),T(b)
            if st==MERGE: assert a==b
    print("selftest ok")

if __name__=="__main__":
    selftest()
