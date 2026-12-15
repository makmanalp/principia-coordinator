#!/usr/bin/env python3
"""Sorbet101: low-memory exact check of worked examples of n-157690159d (never builds 2^a with a~1e8).
C=(2^(d+a)-c)/3^e, B=2^a-12, a=812+66t. Orbits tracked as affine maps alpha*X+beta (X=2^a), parity from residues mod 2^300."""
from fractions import Fraction as F
M2=2**300
def orbit(res,al,be,k):
    """x = al*X+be exactly, x = res mod 2^300. apply T k times, return (al',be')."""
    for _ in range(k):
        if res%2: res=(3*res+1)//2; al,be=3*al/2,(3*be+1)/2
        else: res//=2; al,be=al/2,be/2
    return al,be
def tmod(x, k2):  # nothing
    pass
def case(name,e,d,c,t0,clk,price):
    a=812+66*t0; D=3**e
    assert (pow(2,d+a,D)-c)%D==0, 'C integral FAIL'
    resC=(-c*pow(D,-1,M2))%M2           # C mod 2^300 (2^(a+d)=0 there)
    resB=(-12)%M2; resRB=(9*-12-1)%M2    # B, R(B)=9X-109
    Cf=(F(2**d,D),F(-c,D)); Bf=(F(1),F(-12)); RBf=(F(9),F(-109))
    RCf=(9*Cf[0],9*Cf[1]-1); resRC=(9*resC-1)%M2
    A1,B1,A2,B2=clk
    x=orbit(resRC,*RCf,A1); y=orbit(resB,*Bf,B1)
    u=orbit(resC,*Cf,A2); v=orbit(resRB,*RBf,B2)
    print(name,'integral ok; T^%d R(C)==T^%d B:'%(A1,B1),x==y,'  T^%d C==T^%d R(B):'%(A2,B2),u==v)
    print('  closed forms: T^%d B = %s'%(B1,y),' T^%d R(B) = %s'%(B2,v))
    # C mod 3456*2^41-ish via modulus trick
    Mt=2**41*27; Nm=(pow(2,d+a,Mt*D)-c); assert Nm%D==0
    Cm=(Nm//D)%Mt
    B_m=(pow(2,a,Mt)-12)%Mt
    print('  C mod1152=%d C mod9=%d B mod1152=%d'%(Cm%1152,Cm%9,B_m%1152))
    k=(Cm//288)  # k mod 12 valid since Mt multiple of 288*12
    print('  C%%288=%d k%%12=%d (k%%12==9 -> 128000 tariff) (x-20)%%2^21=%d (56+72k)%%2^19!=0:%s'%(Cm%288,k%12,(Cm-20)%2**21,(56+72*k)%2**19!=0))
    print('  W1(C)=%d*C expected %d ; ratio bound 2^d/3^e = %.4f -> price ratio < %.4f'%(81000 if k%12!=9 else 128000, price, 2**d/3**e, 2**d/3**e))
case('row224 e=18',18,28,9268775020,1795497,(33,5,32,4),81000)
case('row314 e=17',17,25,1160988362,44310777,(30,5,29,4),243000)
