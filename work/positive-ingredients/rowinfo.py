# Inspect the one-family certificate rows hit by structured positive sources.
import sys
from collections import Counter
D=sys.argv[1]
L={'H':(2,0,1,0),'D':(1,0,2,0),'O':(2,1,3,2),'I':(3,2,2,1),'G':(144,10,1296,89),'R':(1296,89,144,10),'A':(2,1,8,5),'J':(8,5,2,1)}
def run(r,h,w):
    a,s=4*r+3,4*h; gates=[]
    for ch in w:
        m,d,M,Dd=L[ch]
        assert a%m==d and s%m==0
        k0,k1=(a-d)//m,s//m
        if ch in 'GR': gates.append((ch,144*k0+10,144*k1))
        a,s=M*k0+Dd,M*k1
    return a,s,gates
rows=[(int(r),int(h),w) for r,h,w in (l.split() for l in open(D))]
print('rows',len(rows))
hs=Counter(h for r,h,w in rows)
print('distinct h',len(hs),'max h',max(hs),'h values sample',sorted(hs)[:12], sorted(hs)[-5:])
ng=Counter(sum(ch in 'GR' for ch in w) for r,h,w in rows); print('gates per row',sorted(ng.items()))
def rowof(n):
    return [(r,h,w) for r,h,w in rows if (n-4*r-3)%(4*h)==0]
for n in (-1,2**200-1,3*2**200-1,5*2**200-1, 7, 27, 31):
    R=rowof(n)
    for r,h,w in R:
        a,s,g=run(r,h,w)
        print('n=%s row r=%d h=%d (h=2^%s*%d) word=%s\n   out a=%d s=%d ratio s/4h=%s gates=%s'%(n if abs(n)<10**6 else 'big',r,h,(h&-h).bit_length()-1,h//(h&-h),w,a,s,s/(4*h),g))
