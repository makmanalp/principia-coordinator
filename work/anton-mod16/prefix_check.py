#!/usr/bin/env python3
"""Reproduce anton's n=11 blanket-prefix counterexample: first odd x with prefix sum_{odd x'<=x} f(R^{9} x')/x' > 0."""
from fractions import Fraction
import sys
sys.path.insert(0,'.')
from ref import Rq,SC
n=int(sys.argv[1]) if len(sys.argv)>1 else 11
pref=Fraction(0); 
for x in range(1,20001,2):
    y=x
    for _ in range(n-2):
        y=Rq(y,1)
        if y is None: break
    if y is not None: pref+=SC.get(y%16,0)*Fraction(1,x)
    if pref>0:
        print("n",n,"first positive prefix at x=",x,"sum=",float(pref),"=",float(pref)*1e10,"e-10 ; y=",y,y%16); break
else: print("no positive prefix up to 20000")
