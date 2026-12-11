#!/usr/bin/env python3
"""Exact-integer replay for think-b10cc73f0998 (arbitrary-time 21-step visitor vs half-companion switches)."""
import sys
from itertools import product
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def it(n,k):
    for _ in range(k): n=T(n)
    return n
def slope(k,n):
    s=1
    for _ in range(k):
        if n%2: s*=3
        n=T(n)
    return s
ADD=[(6,5,1,15,7),(4,10,81,1275,1007),(5,11,81,2247,1775),(0,9,729,433,303),(0,9,729,604,423),(6,12,81,303,239),
(1,10,729,273,191),(4,13,729,6891,4839),(4,13,729,8907,6255),(4,13,729,10251,7199),(0,11,2187,325,303),(0,11,2187,919,859),
(0,11,2187,991,927),(0,11,2187,1000,935),(0,11,2187,1090,1019),(0,11,2187,1171,1095),(0,11,2187,2170,2031),
(1,12,2187,111,103),(1,12,2187,1213,1135),(1,12,2187,1623,1519)]
def short12(r):
    for j in range(13):
        x=it(r,j)
        if 0<x<r and slope(j,r)<=2**j: return True
    return False
def candidate(n):
    if n%16 not in (7,11,15): return False
    if n%9 not in (0,1,3,6,7): return False
    if n%81==10 or n%729==592 or n%2187 in (205,273): return False
    if short12(n%4096): return False
    return all(n%(2**a*f)!=res for a,_,f,res,_ in ADD)
def v2(x):
    k=0
    while x%2==0: x//=2;k+=1
    return k
def ortv_covered(n):
    s=v2(n+1)
    for R in range(0,s-2):
        v=(n+1)>>(R+3)
        if v>0 and 2**R*v>1 and (3**R*v)%16384==7293: return True
    return False
def switch(U):
    """landed AllOddExit half-companion residue tests at U=2^(j+1)u-1; returns name or None"""
    if U%2==0: return None
    s=v2(U+1); u=(U+1)>>s; j=s-1; x=3**j*u
    if x%4==3: return 'gap3'
    if x%256==185: return '185'
    if x%512==237: return '237'
    return None
def live(n):
    x=n
    for i in range(n.bit_length()+1):   # drops n (log2 n +1) n : check i=1..log2+1 (bit_length = log2+1)
        x=T(x)
        if x<n: return False
    return True
C=8571; M=2**104
def word_data(word):
    """word: tuple of parities (1 odd). returns rho mod 2^h, beta, o with T^h(rho+2^h z)=beta+3^o z"""
    # build rho bit by bit: T^i(rho + 2^i z) = b_i + 3^(o_i) z
    rho=0; b=0; o=0
    for i,p in enumerate(word):
        if b%2!=p:           # flip z's low bit: rho += 2^i, b += 3^o
            rho+=2**i; b+=3**o
        if p: b=(3*b+1)//2; o+=1
        else: b//=2
    x=rho
    for p in word:
        assert x%2==p; x=T(x)
    assert x==b
    return rho,b,o
def member(word,r,tern,idx=0):
    """least n (idx-th) with prefix word, T^h n = 2^(r+21) w -1, 3^r w = 8571 mod 2^104, n = tern mod 2187"""
    h=len(word); rho,beta,o=word_data(word)
    cr=C*pow(3**r,-1,M)%M
    m=r+125
    # beta+3^o z = 2^(r+21)cr-1 mod 2^m
    z=((2**(r+21)*cr-1-beta)*pow(3**o,-1,2**m))%2**m
    nu=rho+2**h*z; mod=2**(h+m)
    k=((tern-nu)*pow(mod,-1,2187))%2187
    return nu+mod*(k+2187*idx), mod*2187
if __name__=='__main__':
    # 0. seven-step family inside the time-7 half-companion switch
    bad=0
    for r in range(41,90):
        cr=C*pow(3**r,-1,M)%M
        # 77+2187 j = 2^(r+21) w, w = cr mod 2^104
        for extra in range(3):
            w0=None
            for q in range(2187*4):
                w=cr+M*q
                if (2**(r+21)*w-77)%2187==0:
                    w0=w
                    if extra==0: break
                    extra-=1
            j=(2**(r+21)*w0-77)//2187; n=39+1152*j; U=it(n,7)
            assert U==76+2187*j==2**(r+21)*w0-1
            b=(U-1)//2; J=r+20
            assert switch(U)=='gap3' and 0<b<n and it(U,3+J)==it(b,2+J)
            a=2**r*w0-1; assert it(n,7+r+125)==it(a,r+104) and a<n
    print('seven-step: half-companion (T^7 n -1)/2 < n merges (gap>=3) on all tested Paid members, r=41..89')
    # residues of later companions
    print('3^20*8571 mod 4 =',3**20*C%4,'; 3^19*8571 mod 512 =',3**19*C%512, '(185 mod 256? ',3**19*C%256==185,' 237 mod 512? ',3**19*C%512==237,')')
