from fractions import Fraction as F
import itertools
def ratio(w): return F(3**sum(w),2**len(w))
res={}
for r in (9,10,11):
    good=[]
    for tail in itertools.product((0,1),repeat=r):
        X=(1,1,1,1)+tail
        if all(ratio(X[:i])>=F(9,4) for i in range(4,r+5)) and ratio(X)>=F(2187,256):
            good.append(X)
    res[r]=good
    print(r,len(good))
import json
json.dump({r:[int(''.join(map(str,X[4:])) or '0',2) for X in g] for r,g in res.items()},open('xmasks.json','w'))
