#!/usr/bin/env python3
"""(a) share of bit lengths Lam in [3004, LMAX] with proven coverage u >= 0.1351 (above the landed 13.5005% miss bound)
and u >= 0.13125 (u/131.25 >= 1/1000);  (b) gap check 2^i - 3^(O_i - 1) >= 4i/3 for 7 <= i <= LMAX (Live => ballot).
usage: frac.py LMAX"""
import sys,os
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"blocks.py")).read().replace('if __name__=="__main__" else 400','')
g={"__name__":"blocks"}; exec(src,g)
LMAX=g["LMAX"]; us=[g["report"](L)[0] for L in range(3004,LMAX+1)]
print("Lam 3004..%d: share with u>=0.1351: %.3f ; with u>=0.13125: %.3f ; mean u %.4f"%(LMAX,sum(u>=0.1351 for u in us)/len(us),sum(u>=0.13125 for u in us)/len(us),sum(us)/len(us)))
mo=g["mo"]; bad=[i for i in range(7,LMAX+1) if 3*(2**i-3**(mo[i]-1))<4*i]
print("gap check failures:",bad)
