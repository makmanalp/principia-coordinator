# exact sum-density (rigorous upper bound) of H1 Edge images of a given list's six tickets
import json,sys,re
from math import gcd
from fractions import Fraction as Fr
exec(open('../g20/py/lib.py').read())
exec(open('verify.py').read().split("if __name__")[0])
d=json.load(open('../g20/data.json')); BK=d['Row314CarrySix.Book']
def bound(forms):
    C6=CSet()
    for c,m in forms:
        for x in restrict(c,m,946,4608): C6.add(*x)
    W=Fr(0); nb=0
    for f,gs,name in BK:
        fc,fs=f; ts=CSet()
        for a,m in C6.items():
            g=gcd(fs,m)
            if (a-fc)%g: continue
            mm=m//g; ts.add(((a-fc)//g*pow(fs//g,-1,mm))%mm if mm>1 else 0,mm)
        ts=ts.prune()
        if not ts.n: continue
        nb+=1; tw=sum(Fr(1,mm) for _,mm in ts.items())
        for gc,gsl in gs:
            # only gates that can be H1 (82 mod 576)
            if restrict(gc,gsl,82,576): W+=tw/gsl*Fr(576,576//gcd(576,gsl)) if False else tw/gsl
    return W*576,nb
for a in sys.argv[1:]:
    if '=' in a:
        nm,fn=a.split('='); forms=[(c,s) for (c,s),j,bw,dg,p in parse(open(fn).read())]
    else:
        nm=a; forms=[tuple(x) for u in d['Row314TwoFamilyIndependentOne.Used'] if u[2].split('.')[-1]==a for x in u[1]]
    w,nb=bound(forms); print(nm,'forms',len(forms),'books hit',nb,'sum density of all gate images x576 = %.3e'%float(w))
