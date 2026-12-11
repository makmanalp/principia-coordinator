import sys,io,contextlib,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from tree import run,classify,v
from phys import rays,scan,fate
with contextlib.redirect_stdout(io.StringIO()):
    ex,_=run(39,576,int(sys.argv[1]),24)
N=int(sys.argv[2]); E=14; c3=1
print("ray311",rays[311])
ok=0
for (d,a,M,j,i,word,yc,ys) in ex:
    # source n = 39+576(a+M t'); walk j steps to z, B* from z=-1
    c,s=39+576*a,576*M
    for _ in range(j):
        if c%2==0: c,s=c//2,s//2
        else: c,s=(3*c+1)//2,3*s//2
    ts=Fr(-1-c,s); k=a+M*ts; Bs=10+144*k
    assert Bs.denominator%2==1
    res=scan(Bs,c3)
    others=[r for r in res if r[0]!=0 and r[3]!='dead']
    line="class k=%d mod %d j=%d word=%s B*=%s compat=%d live-others=%s"%(a,M,j,word,Bs,len(res),[r[0] for r in others])
    good=True
    for r in others:
        sb,ss,pb,ps=r[1]
        # integer B = B0 + 2^N 3^E t,  B0 = CRT(B* mod 2^N, c3 mod 3^E)
        b2=Bs.numerator*pow(Bs.denominator,-1,2**N)%2**N
        m2,m3=2**N,3**E
        B0=(b2*m3*pow(m3,-1,m2)+c3*m2*pow(m2,-1,m3))%(m2*m3)
        assert (B0-pb)%ps==0
        xc=sb+ss*((B0-pb)//ps); xs=ss*m2*m3//ps
        cl=classify(xc,xs,12)
        line+=" | ray %d: %s"%(r[0],cl[:4] if cl[0]=='meet' else cl)
        if cl[0]!='meet': good=False
    if good: ok+=1
    print(line)
print("classes",len(ex),"all-other-live-requests-gate-free",ok)
