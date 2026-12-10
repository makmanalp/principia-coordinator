# One-gate Mersenne family: row (r=1471,h=1728), sources n_j = 2^j-1, j = 1 mod 18, j>=19.
import sys
from fractions import Fraction as Fr
D=sys.argv[1]
L={'H':(2,0,1,0),'D':(1,0,2,0),'O':(2,1,3,2),'I':(3,2,2,1),'G':(144,10,1296,89),'R':(1296,89,144,10),'A':(2,1,8,5),'J':(8,5,2,1)}
rows={(int(r),int(h)):w for r,h,w in (l.split() for l in open(D))}
w=rows[(1471,1728)]; print('word',w)
def trace(n,sign=1):
    # sign=-1: mirrored world (apply the laws to -n)
    x=sign*n; out=[]
    for ch in w:
        m,d,Mm,Dd=L[ch]
        assert x%m==d,(n,ch)
        x=Mm*((x-d)//m)+Dd
        out.append((ch,sign*x))
    return out
# affine forms: x = al*n + be after each letter
al,be=Fr(1),Fr(0)
for ch in w:
    m,d,Mm,Dd=L[ch]
    al,be=al*Mm/m, (be-d)*Mm/m+Dd
    print(ch,'x = (%s) n + (%s)'%(al,be), '  at n=2^j-1: (%s) 2^j + (%s)'%(al,be-al))
for j in (19,37):
    print(j,[(c,x) for c,x in trace(2**j-1)])
print('mirror j=19',trace(2**19+1,-1))
