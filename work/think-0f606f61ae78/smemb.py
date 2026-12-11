# S membership of the helper C along each admissible affine entrance family (forms.py output). python3 -I smemb.py <E> <nsamples>
import sys,pickle,random
sys.path.insert(0,'<repo>/work/audit-R3')
from decode import load
rays=load('<repo>/work/audit-R3/lean/TriplingMersenneSupport.lean')
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def drops(n):
    x=n
    for i in range(n.bit_length()+1):
        if 0<x<n: return True
        x=T(x)
    return False
def rows(c):
    out=[]
    if c%144!=10: return out
    for i,(n0,s,p0,P) in enumerate(rays):
        if P>0 and p0<=c and (c-p0)%P==0:
            out.append((i,not drops(n0+s*((c-p0)//P))))
    return out
def inS(c): return any(l for _,l in rows(c))
E=int(sys.argv[1]); NS=int(sys.argv[2])
low,up,off=pickle.load(open('adm_%d.pkl'%E,'rb'))
random.seed(7)
tot=[0,0,0,0]
for name,L,mod in (('LOW',low,144),('UP',up,1296)):
    L.sort(key=lambda z:(z[6],len(z[1])))
    for rho,path,K,al,be,r,R,ss in L:
        nB=nBS=nC=nboth=0; ex=None; rowsC={}
        for n in range(NS):
            s=random.choice(ss)+mod*(n if n<NS//2 else random.getrandbits(30))
            t=r+R*s; y=al+be*s; B=(8192*t-34)//3
            assert (8192*t-34)%3==0 and B%144==10
            C=y if name=='LOW' else (y+1)//9
            assert C%144==10 and C<B
            rc=rows(C); cS=any(l for _,l in rc)
            for i,l in rc: rowsC[i]=rowsC.get(i,0)+1
            bS=inS(B)
            nB+=1; nBS+=bS; nC+=cS; nboth+=(bS and cS)
            if bS and cS and (ex is None or B<ex[0]): ex=(B,C,t)
        print(name,'rho=%.1f'%float(rho),path,'t=%d mod %d'%(r,R),'samples',nB,'B in S',nBS,'C in S',nC,'both',nboth,'smallest both (B,C,t)',ex,'C rays hit',len(rowsC),flush=True)
