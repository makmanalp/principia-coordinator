import sys
sys.path.insert(0,'<repo>/work/varclock')
from relauto import *
# minimal merging words from a state, up to length L, excluding F1 (O^n E E)
def mw(st,L):
    out=[]; fr=[('',st)]
    for d in range(L):
        nf=[]
        for w,s in fr:
            for b in (0,1):
                t=step(s,b); w2=w+'EO'[b]
                if t==MERGE: out.append(w2)
                else: nf.append((w2,t))
        fr=nf
    return out
ws=mw((1,2,1),14)
import re
non=[w for w in ws if not re.fullmatch(r'O*EE',w)]
print(len(ws),len(non))
for w in non[:60]:
    st=(1,2,1); path=[]
    for ch in w:
        st=step(st,'EO'.index(ch)); path.append(st)
    print(w,len(w),path[:len(w)-1][-6:])
