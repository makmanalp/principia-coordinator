# CheapSix population of book b59049_36992 in the index j (B = 714655666 + 272097792 j)
import json,re,sys
from math import gcd
from fractions import Fraction as Fr
S=sys.argv[1]; L=S+'/lean/'
exec(open(S+'/py/lib.py').read()) if __import__('os').path.exists(S+'/py/lib.py') else exec(open('<repo>/work/goober20/lib.py').read())
data=json.load(open(S+'/data.json'))
BK=data['Row314CarrySix.Book']; USED=data['Row314TwoFamilyIndependentOne.Used']
txt=open(L+'Row314TwoFamilyLower.lean').read()
SIXIMG=[(int(a),int(b)) for a,b in re.findall(r': SixImages \((\d+)\+(\d+)\*t\)',txt)]
C6=CSet(); src={}
for f,rs,name in USED:
    for c,m in rs:
        for x in restrict(c,m,946,4608):
            if C6.add(*x): src[x]=('used',name,c,m)
for f,gs,name in BK:
    for c,m in gs:
        for x in restrict(c,m,946,4608):
            if C6.add(*x): src[x]=('edge',name,c,m)
for c,m in SIXIMG:
    for x in restrict(c,m,946,4608):
        if C6.add(*x): src[x]=('siximg','',c,m)
c6=C6.items(); print('CheapSix classes',len(c6))
fc,fs=714655666,272097792
bk=[b for b in BK if tuple(b[0])==(fc,fs)]; print([b[2] for b in bk], len(bk[0][1]))
ts=CSet(); raw=[]
for a,m in c6:
    d=gcd(fs,m)
    if (a-fc)%d: continue
    mm=m//d
    r=((a-fc)//d*pow(fs//d,-1,mm))%mm if mm>1 else 0
    raw.append((r,mm,src[(a,m)]))
    ts.add(r,mm)
ts=ts.prune()
print('raw',len(raw),'pruned',ts.n)
from collections import Counter
print(Counter((mm&-mm, mm//(mm&-mm)) for r,mm,_ in raw).most_common(40))
json.dump([(r,mm,s) for r,mm,s in raw],open(sys.argv[2],'w'))
