import sys
from itertools import product
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fam import *
out=[]
for h in range(3,13):
    for word in product((0,1),repeat=h):
        if word[-1]!=0 or word[0]!=1: continue
        o=0; ok=True
        for i,b in enumerate(word,1):
            o+=b
            if 3**o<=2**i: ok=False;break
        if not ok or 3**o<=2**(h+1): continue
        full=word+(1,)*21
        rho,beta,_=word_data(full)   # n mod 2^(h+21)
        if rho%128==39 or rho%16 not in (7,11,15) or short12(rho%4096): continue
        # source-level switch and ORTV (depend on low bits only)
        big=rho+2**(h+21)*12345
        if switch(big) or ortv_covered(big): continue
        # arbitrary-time switches inside prefix: need residue test fail or U_i>=2n+1 (ratio test)
        x=big; bad=False; oo=0
        for i in range(1,h):
            oo+=word[i-1]; x=T(x)
            if switch(x) and 3**oo<2**(i+1): bad=True;break   # U_i<2n roughly
        if bad: continue
        terns=[t for t in range(2187) if t%3!=0 and candidate((rho+2**(h+21)*((t-rho)*pow(2**(h+21),-1,2187)%2187))%(4096*2187)) ]
        # candidate depends on n mod 4096*2187; rho mod 4096 fixed since h+21>=12
        if terns: out.append((h,word,rho,o,len(terns),terns[:3]))
    if out: break
for x in out[:10]: print(x)
print(len(out))
