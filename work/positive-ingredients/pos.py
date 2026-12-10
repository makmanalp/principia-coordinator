# Positive world: the one-gate Mersenne family c_j=(2^(j+5)-34)/3, j=1 mod 18.
# (1) Q(c_j) instance check + where the two arms first coalesce; (2) certificate contraction bounds; (3) other one-gate Mersenne rows.
import sys
from fractions import Fraction as Fr
D=sys.argv[1]; J=int(sys.argv[2])
def T(x): return x>>1 if not x&1 else (3*x+1)>>1
def orbit(x):
    o=[x]
    while x!=1: x=T(x); o.append(x)
    return o
print('j  bits(c_j)  steps(c_j)  steps(9c_j-1)  merge_bits  label_threshold_bits(c_j/K)  merge_step_on_c_arm')
K=196609
for j in range(19,J,18):
    c=(2**(j+5)-34)//3; assert c%144==10
    assert orbit(2**j-1)[j]==3**j-1
    a=orbit(c); b=orbit(9*c-1); sa={x:i for i,x in enumerate(a)}
    m=next(x for x in b if x in sa)
    if j<200 or j%180==19: print(j,c.bit_length(),len(a),len(b),m.bit_length(),(c//K).bit_length(),sa[m])
L={'H':(2,0,1,0),'D':(1,0,2,0),'O':(2,1,3,2),'I':(3,2,2,1),'G':(144,10,1296,89),'R':(1296,89,144,10),'A':(2,1,8,5),'J':(8,5,2,1)}
rows=[(int(r),int(h),w) for r,h,w in (l.split() for l in open(D))]
def aff(w):
    al,be=Fr(1),Fr(0); g=[]
    for ch in w:
        m,d,Mm,Dd=L[ch]
        if ch=='G': g.append((al,be))
        al,be=al*Mm/m,(be-d)*Mm/m+Dd
        if ch=='R': g.append((al,be))
    return al,be,g
rat=[aff(w)[0] for r,h,w in rows]
print('row contraction ratio: min',min(rat),float(min(rat)),'max',max(rat),'rows with ratio 1:',sum(x==1 for x in rat))
idx={}
for r,h,w in rows: idx.setdefault(4*h,{})[4*r+3]=(r,h,w)
seen=set()
for j in range(20,20+486):
    n=2**j-1
    for M,d in idx.items():
        if n%M in d:
            r,h,w=d[n%M]
    if (r,h) in seen: continue
    seen.add((r,h)); al,be,g=aff(w)
    if len(g)==1:
        print('j=%d row(%d,%d) parent=(%s)2^j+(%s) output=(%s)2^j+(%s)'%(j,r,h,g[0][0],g[0][1]-g[0][0],al,be-al))
