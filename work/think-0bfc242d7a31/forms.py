import sys
from fractions import Fraction as F
from collections import Counter
sys.argv=['x','14','5','50']
src=open('lowwit.py').read().split("cnt={'D'")[0]
exec(src)
C=Counter(); ex={}
for r in range(3,M,8):
    c,w=classify(r)
    if c=='L':
        p,q=w; a=F(q,M); b=p-a*r
        C[(a,b)]+=1; ex.setdefault((a,b),r)
tot=sum(C.values())
for (a,b),k in C.most_common(40): print('m = %s n + %s'%(a,b), k, '%.4f'%(k/tot), 'e.g. n=%d'%ex[(a,b)])
print(len(C),'forms',tot)
