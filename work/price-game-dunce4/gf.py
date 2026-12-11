# Gate-free cells of row 314: B=82+288h with T^m(B)=T^m(9B-1) and oddcount(B)=oddcount(9B-1)+2 over m steps
# => identity for the whole class h mod 2^(m-5) (affine).  Exact scan, first depth m at which the class coalesces.
from fractions import Fraction as F
import sys
MM=int(sys.argv[1])
def v2(x): return (x&-x).bit_length()-1
def cls(h):
    own=v2(46+162*h); comp=v2(56+216*h)
    if own>=6 or comp>=7: return None
    if own==2: return 'o26' if comp==6 else ('sp' if h%32768==20871 else 'o25')
    return 'o%d'%own
share={}; ex={}
done=set()   # (m,res) closed classes
for m in range(6,MM+1):
    P=1<<(m-5)
    for h in range(P):
        if any((mm,h%(1<<(mm-5))) in done for mm in range(6,m)): continue
        B=82+288*h; x,y=B,9*B-1; o1=o2=0
        for _ in range(m):
            if x&1: x=(3*x+1)//2; o1+=1
            else: x//=2
            if y&1: y=(3*y+1)//2; o2+=1
            else: y//=2
        if x==y and o1==o2+2:
            # class of the cell must be uniform: need h mod P to determine class (m-5 > needed bits) -> check a few lifts
            cs={cls(h+P*j) for j in range(64)}
            done.add((m,h))
            for c in cs:
                share.setdefault(c,{}).setdefault(m,F(0)); share[c][m]+=F(1,P*len(cs)); ex.setdefault((c,m),(h,P))
tot={'o1':F(1,2),'o3':F(1,8),'o4':F(1,16),'o5':F(1,32),'o26':F(1,16),'o25':F(1,8)-F(1,32768),'sp':F(1,32768),None:F(1,32)+F(1,16)}
for c in share:
    s=sum(share[c].values())
    print(c,'gate-free share of class = %s = %.5f'%(s/tot[c],s/tot[c]),'by depth:',{m:str(v/tot[c]) for m,v in sorted(share[c].items())})
for k in sorted(ex,key=str): print(' first cell',k,'h = %d mod %d'%ex[k])
