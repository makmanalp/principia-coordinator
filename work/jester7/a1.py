import sys; sys.path.insert(0,"<repo>/work/jester7")
from ap import *
B0,BS=65170,147456
gates=[(n,i,C,S) for n,f in FOOT.items() for i,(C,S) in enumerate(f)]
print('foot lists',len(FOOT),'gates',len(gates),'catalog books',len(CAT),'lists in catalog',len({c[2] for c in CAT}))
print('non 2,3 slopes',sum(1 for n,i,C,S in gates if S!=2**( (S&-S).bit_length()-1)*3**0 and False))
FB=[]
for n,i,C,S in gates:
    c=solve(B0,BS,C,S)
    if c: FB.append((n,i,C,S,c))
print('gates meeting B:',len(FB))
cls=[x[4] for x in FB]
R=reduce(cls); print('reduced classes',len(R))
import collections
print('moduli',collections.Counter(m for r,m in R).most_common(8))
mu=measure(R); print('density of Foot among 226-buyers t:',mu,float(mu))
json.dump(FB,open('FB.json','w'))
