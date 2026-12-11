# For the admissible entrance families: members with B in S (and Residual4 via test4), C in S; signed data (m,o,z);
# and whether the OTHER arm of C meets B's own chain/high tower structurally.  python3 -I arms.py <E> <nfam> <nsamp>
import sys,pickle,random
sys.path.insert(0,"<repo>/work/think-bd366b6c45d1")
from nat2 import *   # rays, T, live_rows, test4
E=int(sys.argv[1]); NF=int(sys.argv[2]); NS=int(sys.argv[3])
low,up,off=pickle.load(open('adm_%d.pkl'%E,'rb'))
def inS(c): return any(r[1] is None for r in live_rows(c))
def clock(y,N):
    x=y;m=o=0
    while x!=N:
        o+=x&1; x=T(x); m+=1
        assert m<2000
    return m,o
def orbit(x,n):
    s=[]
    for _ in range(n): s.append(x); x=T(x)
    return s
random.seed(11)
for name,L,mod in (('LOW',low,144),('UP',up,1296)):
    L.sort(key=lambda z:(z[6],len(z[1])))
    for rho,path,K,al,be,r,R,ss in L[:NF]:
        st=dict(n=0,BS=0,CS=0,both=0,bothR4=0,otherTower=0); exs=[]; zmin=None
        for n in range(NS):
            s=random.choice(ss)+mod*(n if n<NS//2 else random.getrandbits(24))
            t=r+R*s; y=al+be*s; B=(8192*t-34)//3
            h=(t&-t).bit_length()-1; w=t>>h; N=3**(h+5)*w-1; Nh=3**(h+8)*w-1
            C=y if name=='LOW' else (y+1)//9; other=9*C-1 if name=='LOW' else C
            m,o=clock(y,N); a=(-y)%(1<<m)
            if a==0: a=1<<m
            W=(y+a)>>m; z=3**o*W-N
            assert o>=h+6 and (z-1)%3**(h+5)==0 and (z-1)%3**(h+6)!=0 and z>136
            zmin=z if zmin is None else min(z,zmin)
            st['n']+=1; bS=inS(B); cS=inS(C); st['BS']+=bS; st['CS']+=cS
            if bS and cS:
                st['both']+=1; r4=not test4(B)[0]; st['bothR4']+=r4
                # other arm vs B's chain up to the high tower top
                chainB=set(orbit(B,h+8+6+1)); assert Nh in chainB
                hit=[i for i,x in enumerate(orbit(other,6*other.bit_length())) if x in chainB]
                st['otherTower']+=bool(hit)
                if r4 and len(exs)<2: exs.append((B,C,t,h,m,o,z,hit[:1]))
        print(name,path,'t=%d mod %d'%(r,R),'y=%d+%d s'%(al,be),st,'min z',zmin,'ex (B,C,t,h,m,o,z,otherhit)',exs,flush=True)
