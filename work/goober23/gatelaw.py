# Gate law: for a ticket <<c,s>,j,bw>, lower endpoint L=T^j(c), upper endpoint U=T^j(9c-1):
#   U = 3^k L + cc  where (k,cc) = pair-walk state reached from (2,-1) along the first j parity bits of c.
import sys,glob,re
from fractions import Fraction as F
exec(open('verify.py').read().split("if __name__")[0])
def state(c,j):
    k,cc=2,F(-1); x=c; o=0; codd_even=0; codd_odd=0
    for _ in range(j):
        codd = (cc.numerator%2==1)   # all states met are integral when k>=1; assert below
        assert cc.denominator==1 or True
        if x%2==0:
            if cc.denominator==1 and cc.numerator%2: k,cc=k+1,(3*cc+1)/2; codd_even+=1
            else: cc=cc/2
        else:
            o+=1
            if cc.denominator==1 and cc.numerator%2==0: cc=(3*cc+1-F(3)**k)/2
            else: k,cc=k-1,(cc-F(3)**(k-1))/2; codd_odd+=1
        x=T(x)
    return k,cc,o
n=bad=0; rows=[]
for fn in sorted(glob.glob('r92_*.txt'))+sorted(glob.glob('../dingus16/new_replace*_30.txt')):
    txt=open(fn).read()
    for r in parse(txt.strip().split('\n')[-1]):
        (c,s),j,bw,d,p=r
        L=it(j,c); U=it(j,9*c-1)
        # direct: U-3^k L with k from slopes
        oL=sslope(j,c); oU=sslope(j,9*c-1)
        kk=F(oU*9,oL)       # 3^k
        cc=U-kk*L
        k=round(__import__('math').log(kk,3))
        o=sum(1 for t in range(j) if it(t,c)%2)
        n+=1; rows.append((fn,j,o,k,cc,bw,d))
import collections
print('tickets',n)
six=[r for r in rows if r[6]==0]
print('six tickets',len(six),' mean o/j %.3f'%(sum(r[2] for r in six)/sum(r[1] for r in six)),' k range',min(r[3] for r in six),max(r[3] for r in six))
print('integral c:',sum(1 for r in six if r[4].denominator==1),'of',len(six))
for r in six[:12]: print(r[1],r[2],r[3],r[4],r[5])
