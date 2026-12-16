#!/usr/bin/env python3
"""Stdlib reference for the audit of 'Catalan parity words' (anton / uimspeedrun, n-891f4f406b).
Re-implemented from the written spec only. Checks, for n <= NMAX:
  - x_w = least positive residue of -sum 2^{t_i} 3^{-i-1} mod 4^n over ballot words (count Cat(n-1), odd, distinct)
  - membership criterion (1) against direct iteration of T, and against an exhaustive scan of odd x < 4^n (n <= 9)
  - masses M_n on [1,X_n], (X_n,Y_n], (Y_n,4^n) for q = 1, 5, -1 (list for 3x+q is q*x_w mod 4^n)
"""
import sys, math
from fractions import Fraction
def ballot_words(n):            # words of length 2n-2, balanced, zeros >= ones in every prefix
    out=[]
    def rec(w,z,o):
        if len(w)==2*n-2: out.append(w); return
        if z<n-1: rec(w+'0',z+1,o)
        if o<z: rec(w+'1',z,o+1)
    rec('',0,0); return out
def xw(w,n,q=1):
    p='1'+w+'1'; mod=4**n; ts=[i for i,c in enumerate(p) if c=='1']; assert len(ts)==n+1 and ts[-1]==2*n-1
    inv3=pow(3,-1,mod); s=0
    for i,t in enumerate(ts): s+= (1<<t)*pow(inv3,i+1,mod)
    return (-q*s)%mod
def first_passage(x,q,cap):     # first t with (#odd - #even among first t shortcut inputs) == 2, else None
    e=0
    for t in range(1,cap+1):
        if x&1: x=(3*x+q)//2; e+=1
        else: x//=2; e-=1
        if e==2: return t
    return None
def crit1(x,n,q=1):             # criterion (1): B_i=2i-s_i<=0 for i<n, B_n=1 (s_i = shortcut time of i-th odd iterate)
    s=0
    for i in range(n+1):
        if 2*i-s>0: return i==n and 2*i-s==1
        if i==n: return False
        x=3*x+q; e=0
        while x%2==0: x//=2; e+=1
        s+=e
    return False
NMAX=int(sys.argv[1]) if len(sys.argv)>1 else 12
G=math.log(4/3); tot=0
assert sorted(('1'+w+'1') for w in ballot_words(3))==['100111','101011']
for n in range(1,NMAX+1):
    ws=ballot_words(n); cat=math.comb(2*n-2,n-1)//n; assert len(ws)==cat; tot+=cat
    row=[]
    for q in (1,5,-1):
        xs=[xw(w,n,q) for w in ws]
        assert len(set(xs))==cat and all(x&1 for x in xs) and all(0<x<4**n for x in xs)
        for x,w in zip(xs,ws):
            assert first_passage(x,q,2*n)==2*n and crit1(x,n,q)
            # parity word of x is exactly 1w1
            y=x; p=''
            for _ in range(2*n): p+=str(y&1); y=(3*y+q)//2 if y&1 else y//2
            assert p=='1'+w+'1'
        if n<=9:   # exhaustive: odd x<4^n with first passage 2n are exactly the list
            S=set(xs); assert all((first_passage(x,q,2*n)==2*n)==(x in S) and (crit1(x,n,q)==(x in S)) for x in range(1,4**n,2))
        X=(4/3)**n; Y=X*2**(n**(2/3)); c=math.sqrt(math.pi*n)
        row.append((c*sum(1/x for x in xs if x<=X), c*sum(1/x for x in xs if X<x<=Y), c*sum(1/x for x in xs if x>Y)))
    print(n,cat,' '.join('q=%d: %.4f %.4f %.4f |'%(q,*r) for q,r in zip((1,5,-1),row)))
print('total representatives',tot,' targets: G/2=%.4f ln3/4=%.4f'%(G/2,math.log(3)/4))
