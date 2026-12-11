import sys,random
from fractions import Fraction
from collections import Counter
sys.path.insert(0,"<repo>/work/think-bd366b6c45d1")
from nat import rays,T
random.seed(1)
res=Counter(); worst={}; fails=[]
for i,(sb,ss,pb,ps) in enumerate(rays):
    if ps<=0: res['ps0']+=1; continue
    sig=None
    for trial in range(3):
        t=random.getrandbits(300)|(1<<300)
        n=sb+ss*t; B=pb+ps*t
        if B%144!=10: sig=('notparent',); break
        U=9*B-1
        ou=[U]; ol=[B]
        for _ in range(12): ou.append(T(ou[-1])); ol.append(T(ol[-1]))
        x=n; s=None
        for k in range(80):
            if x in ou: s=('U',k,ou.index(x)); break
            if x in ol: s=('B',k,ol.index(x)); break
            x=T(x)
        if sig is None: sig=s
        elif sig!=s: sig=('varies',sig,s); break
    res[sig[0] if sig else None]+=1
    if sig and sig[0] in('U','B'):
        key=sig; worst.setdefault(key,[0,Fraction(10**9)]); worst[key][0]+=1
        worst[key][1]=min(worst[key][1],Fraction(ss,ps))
    else: fails.append((i,sig))
print(res); print(len(fails),fails[:10])
for k in sorted(worst): print(k,worst[k][0],float(worst[k][1]))
