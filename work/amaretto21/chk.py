import sys; sys.path.insert(0,"<repo>/work/doofus7")
from data import *
from math import gcd
txt=src('Row314JointInteriorCore.lean')
pd=re.findall(r'PathData (\S+)',txt); pd=re.findall(r'Path : PathData (\S+)',txt)
print('pd',len(pd),[p for p in pd if p not in defs][:5])
kn=re.findall(r'\| \S+ : Known (\S+)',src('Row314JointCheapCatalog.lean'))
print('kn',len(kn))
P=[(257330,2**18),(128562,2**17),(64562,2**18),(64562,2**16)]
for R,M in P:
    bad=0
    for nm in pd:
        for c,s in get(nm,'Receipt'):
            g=gcd(s,M)
            if R%g==c%g: bad+=1
    for nm in kn:
        for c,s in get(nm,'Gate'):
            g=gcd(s,M)
            if R%g==c%g: bad+=1
    print(R,M,'bad',bad)
print(sum(len(get(n,'Receipt')) for n in pd), sum(len(get(n,'Gate')) for n in kn))
