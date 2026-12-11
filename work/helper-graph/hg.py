"""Helper graph of the landed Three-route certificates (class level) and of the landed profile covers.
Edges were read from the Lean files named in SRC; this script (1) re-checks on exact integers that
each helper lies in the stated class and computes the exact sup ratio, (2) solves the difference
constraints mu(X) > rho(X,Y)*mu(Y) for the smallest top/bottom level ratio, (3) lists classes with
no certificate, (4) tabulates paid natural density per landed rank.  python3 -I hg.py"""
from fractions import Fraction as F
import math,itertools
def v2(x):
    n=0
    while x%2==0: x//=2; n+=1
    return n
def cls(b):
    if b%288==244: return ('224',v2(56+72*(b//288)))
    if b%144==91: return ('303',v2(3*b-1))
    if b%288==82: return ('314',v2(46+162*(b//288)))
    return ('nb',0)
# ---- (1) whole-family certificates of ThreeExtendedSkipRank / ThreeLow224RankWindow
def c303(i,a,n): b=91+144*i; return b,[12052+2**(a+7)*9*n, 29524+2**(a+10)*3*n]
def c314(h,a,n): b=82+288*h; return b,[12052+2**(a+8)*9*n, 7380+2**(a+12)*n]
edges={}  # (callerclass)->{helperclass: max ratio}
def add(X,Y,r,src):
    e=edges.setdefault(X,{}); 
    if Y not in e or e[Y][0]<r: e[Y]=(r,src)
chk=0
for a in range(23,40):
    for n in range(1,4000,2):
        if (2**a*n-272)%432==0:
            b,hs=c303((2**a*n-272)//432,a,n); assert cls(b)==('303',a)
            for h in hs:
                assert h%9==1; k=h//288; assert k%12!=9 and k%16!=1
                add('303>=23',cls(h),F(h,b),'q303_all23'); chk+=1
for a in range(22,40):
    for n in range(1,4000,2):
        if (2**a*n-46)%162==0:
            b,hs=c314((2**a*n-46)//162,a,n); assert cls(b)==('314',a)
            for h in hs:
                k=h//288; assert k%12!=9 and k%16!=1
                add('314>=22',cls(h),F(h,b),'q314_all22'); chk+=1
for j in range(27,45):
    for n in range(1,300,2):
        if (2**j*n-56)%72==0:
            k=(2**j*n-56)//72; b=244+288*k; assert cls(b)==('224',j)
            for h in (307+216*k,235+288*k): add('224>=27',cls(h),F(h,b),'q224_high'); chk+=1
            if j>=39:
                c=(3*b+1072)//4; assert (3*b+1072)%4==0; add('224>=39(alt)',cls(c),F(c,b),'special_paid/q224_iff_q303'); chk+=1
for j in range(61,70):
    for n in range(1,400):
        if (2**j*n-56)%216==0:
            h=(2**j*n-56)//216; b=82+288*h; assert h%4==3 and cls(b)==('314',2)
            c=244+864*h; add('314 h2 companion',('224','>=27') if cls(c)[1]>=27 else cls(c),F(c,b),'companion_paid'); chk+=1
            G=j+1; D=7444+2**(31+G%2)*3**((G-22-G%2)//2)*n
            add('314 h2 companion',cls(D),F(D,b),'companion_paid (ladder7444 helper)'); chk+=1
print('exact helper instances checked:',chk)
# ray certificates (from rays.py output, sup ratios)
for Y,r in [(('224',4),8),(('224',7),9),(('303',4),3),(('303',5),9),(('314',4),F(1602,1000)),(('314',6),F(1,2))]: add('224=19',Y,F(r),'ThreeSaturated224Nineteen ng0..7')
for Y,r in [(('224',3),F(9,2)),(('224',4),4),(('224',5),3),(('303',4),3),(('303',5),F(9,2)),(('303',7),F(3,8)),(('314',6),F(1,2))]: add('224=21',Y,F(r),'ThreeSaturated224TwentyOne gates0..7')
for X in sorted(edges):
    print(X); 
    for Y,(r,s) in sorted(edges[X].items(),key=str): print('    ->',Y,'sup ratio %.4f'%float(r),' [',s,']')
# ---- (2) smallest level spread: paid callers at top (0), each helper class forced down by log(rho)
need={}
def lvl(X): return 0  # all callers here may sit at the top level; chains: companion -> 224>=27 -> 303 h5
for X,e in edges.items():
    for Y,(r,s) in e.items():
        need[Y]=max(need.get(Y,F(1)),r)
# chain companion(1) -> 224>=27 (needs 1/3) -> 303 h5 (needs <= level of 224>=27)
print('forced level ratio top/helper class (strict lower bounds):')
for Y,r in sorted(need.items(),key=str): print('   ',Y,'top/level >',float(r))
print('smallest top/bottom spread supporting all listed certificates: >',max(map(float,need.values())),'; landed 2097152/81 =',2097152/81)
# ---- (4) paid natural density among Bottom parents (224: 1/4, 303: 1/2, 314: 1/4 of Bottom parents)
def d224(S,inf): return sum(F(1,2**(j-2)) for j in S)+(F(1,2**(inf-3)) if inf else 0)
def d303(S,inf): return sum(F(1,2**(a-3)) for a in S)+(F(1,2**(inf-4)) if inf else 0)
def d314(S,inf): return sum(F(1,2**a) for a in S)+(F(1,2**(inf-1)) if inf else 0)
R=[('original rank',1,([20,22,23,24,25,26],27),([37,39],41),([38,40],42)),
   ('W303',384,([20,22,23,24,25,26],27),([31,33,35,36,37,38,39,40],41),([38,40],42)),
   ('W21',384,([20,21,22,23,24,25,26],27),([31,33,35,36,37,38,39,40],41),([38,40],42)),
   ('W19',1024,([],19),([31,33,35,36,37,38,39,40],41),([38,40],42)),
   ('UniformLadder',131072,([],19),([],27),([],26)),
   ('SkipLadder',524288,([],19),([],25),([],23)),
   ('ExtendedSkip',2097152,([],19),([],23),([],22))]
prev=None
print('rank, cap M, paid density of Bottom parents, gain vs previous')
for nm,M,a,b,c in R:
    d=F(1,4)*d224(*a)+F(1,2)*d303(*b)+F(1,4)*d314(*c)
    print(f'  {nm:14s} M={M:8d} paid={float(d):.3e} open={1-float(d):.7f}'+('' if prev is None else f' gain={float(d-prev):.2e}')); prev=d
print('density of lowest classes among Bottom parents: 303 a=4: 1/4, a=5: 1/8; 224 j=3: 1/8, j=4: 1/16; 314 a=1: 1/8, a=2: 1/16')
# ---- profile level (declared bounds in the landed relative covers)
prof={'214':(24583,['213','224','235','303','313','314','325']),'213':(2308,['224','235','303','313','314','325']),
      '313':(3073,['224','235','303','314','325']),'235':(3641,['224','303','314','325']),'325':(3641,['224','303','314'])}
w={'224':1,'303':1,'314':1}
for p in ['325','235','313','213','214']:
    lam,hs=prof[p]; w[p]=lam*max(w[h] for h in hs)
print('profile weights forced by declared bounds:',w,' landed weight 5 =',24583*2308*3073*3641**2)
print('one-family back edge: any parent b <= (2;1,4) parents below 196609*(9b-1); cycle product with 214<=seven rows:',1769481*24583)
