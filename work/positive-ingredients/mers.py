# Mersenne sources n_j = 2^j - 1: which certificate row, gates, and the affine form of parents/outputs.
import sys
from fractions import Fraction as Fr
from collections import Counter
D=sys.argv[1]
L={'H':(2,0,1,0),'D':(1,0,2,0),'O':(2,1,3,2),'I':(3,2,2,1),'G':(144,10,1296,89),'R':(1296,89,144,10),'A':(2,1,8,5),'J':(8,5,2,1)}
rows=[(int(r),int(h),w) for r,h,w in (l.split() for l in open(D))]
idx={}
for r,h,w in rows: idx.setdefault(4*h,{})[4*r+3]=(r,h,w)
def rowof(n):
    for M,d in idx.items():
        if n%M in d: return d[n%M]
def trace(n,w):
    # apply word to integer n; return output and list of (letter, parent c) for gates
    x=n; g=[]
    for ch in w:
        m,d,Mm,Dd=L[ch]
        assert x%m==d,(n,ch)
        if ch=='G': g.append(('G',x))
        x=Mm*((x-d)//m)+Dd
        if ch=='R': g.append(('R',x))
    return x,g
cnt=Counter(); seen={}
for j in range(20,20+162*3):   # period of 2 mod 3^10 is 2*3^9 but rows have 3-part up to 3^10
    n=2**j-1; r,h,w=rowof(n); y,g=trace(n,w)
    cnt[len(g)]+=1
    seen.setdefault((r,h),[]).append(j)
print('gate count over j in [20,506):',sorted(cnt.items()),' distinct rows',len(seen))
for (r,h),js in sorted(seen.items(),key=lambda t:t[1][0])[:40]:
    w=idx[4*h][4*r+3][2]; n=2**js[0]-1; y,g=trace(n,w)
    d=[b-a for a,b in zip(js,js[1:])]
    print('row r=%d h=2^%d*3^%d j=%s step=%s gates=%d len=%d'%(r,(h&-h).bit_length()-1,round(__import__('math').log(h//(h&-h),3)),js[0],sorted(set(d)),len(g),len(w)))
