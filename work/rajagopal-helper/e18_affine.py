#!/usr/bin/env python3
"""Sorbet101: own symbolic affine replay of n-ebcc8322d7 on the paid table. usage: python3 -I e18_affine.py PAID"""
from fractions import Fraction
from pathlib import Path
import sys
def word(n,D,k):
    odds=0
    for _ in range(k):
        if n%2: n=3*n+D; odds+=1
        n//=2
    return Fraction(n,D),Fraction(3**odds,2**k)
rows=[tuple(map(int,l.split())) for l in Path(sys.argv[1]).read_text().splitlines()]
bad=0
for E,t,f,e,d,b,fee,LH,LB,UH,UB,addr in rows:
    D=3**e
    for swapped,helper,buyer in ((f,LH,LB),(1-f,UH,UB)):
        H=9**swapped; j=0 if swapped==f else 1; F=9**j
        sH,fH=word(H*b-swapped*D,D,helper); sB,fB=word(-12*F-j,1,buyer)
        if not (sH==sB and fH*H*Fraction(2**d,D)==F*fB): bad+=1
    if (pow(2,812+66*t+d,9*D)+b-D)%(9*D) or pow(2,66*3**E,9*D)!=1: bad+=1
print('replayed',len(rows),'formulas',len({r[2:6] for r in rows}),'failures',bad)
