# Verify the two-arm helper families exactly and test S membership.  python3 -I verify.py <E> <nsamp>
import sys,pickle,random
from fractions import Fraction as Fr
sys.path.insert(0,"<repo>/work/think-bd366b6c45d1")
from nat2 import *
E=int(sys.argv[1]); NS=int(sys.argv[2])
adm=pickle.load(open('pairadm_%d.pkl'%E,'rb'))
def inS(c): return any(r[1] is None for r in live_rows(c))
def clock(y,N,lim=3000):
    x=y;m=o=0
    while x!=N:
        o+=x&1; x=T(x); m+=1
        if m>lim: return None
    return m,o
random.seed(5); share=Fr(0)
for P,Q,(r,R,p1,p2) in adm:
    # subclass with C = 10 mod 144: t=r+R*s, s mod 9 (C mod 16 is already 10)
    ss=[s for s in range(9) if (P*(r+R*s)+Q)%144==10]
    assert all((P*(r+R*s)+Q).denominator==1 for s in range(9))
    if not ss: print('no mod-9 solution',P,Q); continue
    assert len(ss)==1; s0=ss[0]; r2=r+R*s0; R2=9*R; share+=Fr(1,R2)*27   # share among t=23 mod 27
    st=dict(n=0,BS=0,CS=0,both=0,bothR4=0); ex=[]
    for n in range(NS):
        j=n if n<NS*2//3 else random.getrandbits(40)
        t=r2+R2*j; B=(8192*t-34)//3; C=P*t+Q; assert C.denominator==1; C=int(C)
        h=(t&-t).bit_length()-1; w=t>>h; N=3**(h+5)*w-1; Nh=3**(h+8)*w-1
        assert C%144==10 and 0<C<B and C!=B
        cB=clock(B,Nh); c9B=clock(9*B-1,N); cC=clock(C,Nh); c9C=clock(9*C-1,N)
        assert cB==(h+13,h+9) and c9B==(h+13,h+4) and cC and c9C,(t,cB,c9B,cC,c9C)
        st['n']+=1; bS=inS(B); cS=inS(C); st['BS']+=bS; st['CS']+=cS
        if bS and cS:
            st['both']+=1; r4=not test4(B)[0]; st['bothR4']+=r4
            if len(ex)<2: ex.append(dict(t=t,h=h,B=B,C=C,clockC=cC,clock9C=c9C,R4=r4))
    print('C=(%d t %+d)/%d'%(P.numerator,Q*P.denominator,P.denominator),'t=%d mod %d'%(r2,R2),'B/C~%.3f'%float(Fr(8192,3)/P),st,ex,flush=True)
print('families',len(adm),'total share of t=23 mod 27 classes',float(share))
