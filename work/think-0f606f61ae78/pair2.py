# Is there an affine helper family with one arm in the backward tree of the low tower N and the other arm in the backward tree
# of the high tower N'=3^(h+8)w-1 (or B's chain)?  Forms y=p*t+q valid on t=r mod R.  python3 -I pair.py <E> <caplog>
import sys
from fractions import Fraction as Fr
sys.setrecursionlimit(10000)
E=int(sys.argv[1]); CAP=2**int(sys.argv[2])
def tree(entries):
    out={}
    def rec(al,be,r,R,path):
        key=(Fr(be,R),Fr(al)-Fr(be,R)*r)
        out.setdefault(key,[]).append((r,R,path))
        if 2*be<=CAP*R and len(path)<70: rec(2*al,2*be,r,R,path+'d')
        if be%3==0:
            if al%3==2: rec((2*al-1)//3,2*be//3,r,R,path+'o')
        elif R<27*3**E:
            c=[c for c in range(3) if (al+be*c)%3==2][0]
            rec((2*(al+be*c)-1)//3,2*be,r+R*c,3*R,path+'o')
    for name,co,cst in entries: rec(co*23+cst,co*27,23,27,name)
    return out
lowT=tree([('E%d'%i,2**(6-i)*3**i,-2) for i in range(1,6)])
highT=tree([('F0',256,-1)]+[('F%d'%i,2**(9-i)*3**i,-2) for i in range(1,9)])
print('low forms',len(lowT),'high forms',len(highT))
def compat(c1,c2):
    for r1,R1,p1 in c1:
        for r2,R2,p2 in c2:
            g=min(R1,R2)
            if r1%g==r2%g: return (r1 if R1>=R2 else r2,max(R1,R2),p1,p2)
    return None
adm=[]
n=0
for (p,q),cl in lowT.items():
    # C=y in low tree, 9C-1 in high tree
    k2=(9*p,9*q-1)
    if k2 in highT:
        c=compat(cl,highT[k2])
        if c: n+=1; print('C in tree(N), 9C-1 in tree(N\'): C=%s t %+s'%(p,q),c)
    # 9C-1=y in low tree, C in high tree
    k2=(p/9,(q+1)/9)
    if k2 in highT:
        c=compat(cl,highT[k2])
        if c:
            n+=1; P,Q=k2
            m16=(Q.numerator*pow(Q.denominator,-1,16))%16 if P.numerator%16==0 else None
            tag='ADMISSIBLE-2adic' if (m16==10 and P<Fr(8192,3)) else ''
            triv=(P==Fr(8192,3) and Q==Fr(-34,3))
            if tag: adm.append((P,Q,c))
            if not triv: print('9C-1 in tree(N), C in tree(N\'): C=%s t %+s'%k2,'slope %.1f'%float(P),'C mod 16 =',m16,tag,c)
print('pairs',n)

import pickle; pickle.dump(adm,open('pairadm_%d.pkl'%E,'wb'))
