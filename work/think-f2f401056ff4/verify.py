#!/usr/bin/env python3
"""Independent integer-level check of classes found by search.py.
For class r mod 2^N and height h: build actual z (w=91+6561z=2^h u, 3^(h+9)u=4s+1, s==r mod 2^N),
B=parent(z)=7951690+573308928z, then connect s and 9s+2 by forward T-steps and gates
c->9c-1 (c%144==10, 0<c<B) / 9c-1->c, on concrete integers, bounded steps."""
import sys, random, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from search import classify
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def instance(r,N,h,rng):
    a=h+9; M=2**(N+2)
    # u odd, u == 91*2^-h mod 6561, 3^a u == 4r+1 mod 2^(N+2)
    u2=(4*r+1)*pow(3**a,-1,M)%M
    u3=91*pow(2**h,-1,6561)%6561
    # CRT
    u=(u2*6561*pow(6561,-1,M)+u3*M*pow(M,-1,6561))%(M*6561)
    u+=M*6561*rng.randrange(0,5)
    w=2**h*u; assert (w-91)%6561==0
    z=(w-91)//6561; s=(3**a*u-1)//4; assert s%2**N==r
    X=8192*w; B=7951690+573308928*z; assert 3*B==32*X-34
    return z,u,s,B
def reach(x,B,steps,maxg):
    seen={}
    st=[(x,0,0)]
    while st:
        v,i,g=st.pop()
        while i<=steps:
            if v in seen and seen[v]<=g: break
            seen[v]=g
            if g<maxg:
                if v%144==10 and 0<v<B: st.append((9*v-1,i,g+1))
                if v%1296==89 and 0<(v+1)//9<B: st.append(((v+1)//9,i,g+1))
            v=T(v); i+=1
    return seen
if __name__=="__main__":
    N=int(sys.argv[1]); maxg=int(sys.argv[2]); rng=random.Random(7)
    ok=bad=0; rs=range(2**N)
    for r in rs:
        b=classify(r,N,maxg)
        if b is None: continue
        if b==0: hs=[0,5,40]
        else:
            h=-1
            while b*3**(h+11)<2**(h+21): h+=1
            hs=sorted({0,h}) if h>=0 else []
        for h in hs:
            z,u,s,B=instance(r,N,h,rng)
            A=reach(s,B,3*N,maxg); C=reach(9*s+2,B,3*N,maxg)
            if set(A)&set(C): ok+=1
            else: bad+=1; print("FAIL",r,h,b)
    print("N",N,"verified instances",ok,"failures",bad)
