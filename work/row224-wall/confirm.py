import sys,importlib.util
from fractions import Fraction as F
spec = importlib.util.spec_from_file_location("tree","<repo>/work/row224-low/treelib.py")
T = importlib.util.module_from_spec(spec); spec.loader.exec_module(T)
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import limit
def conf(J,which,V1):
    cL,oL=T.run(20,J+2); cU,oU=T.run(179,J+2); oU+=2
    nu=F(-1-cU,3**oU) if which=='U' else F(-1-cL,3**oL)
    other=(cL+3**oL*nu) if which=='U' else (cU+3**oU*nu)
    if nu.numerator%2==0: return None
    r9=[r for r in range(9) if (pow(2,J,9)*r)%9==2][0]
    nhs=[];neq=True
    for V in range(0,V1+1):
        M2=1<<(V+1)
        r2=nu.numerator*pow(nu.denominator,-1,M2)%M2
        r=(r2+M2*((r9-r2)*pow(M2,-1,9)%9))%(9*M2)
        assert r%2==1
        A=J+3+V;B0=20+(1<<(J+2))*r
        L=T.run(B0,A);L=(L[0],L[1]+2);U=T.run(9*B0-1,A);U=(U[0],U[1]+4)
        neq&=(L!=U)
        lab=U if which=='U' else L
        nhs.append(len(T.helpers(lab[0],lab[1],B0,A)))
    # other label: does it reach -1, and with which grade
    z=other;h=0;seen=set()
    while z!=-1 and z not in seen and z<=-1:
        seen.add(z)
        if z.numerator&1: z=(3*z+1)/2
        else: z=z/2;h+=1
    og=None
    if z==-1: og=(oL if which=='U' else oU)-h
    _,_,Gam,tested,raw,full=limit.enum(J,which)
    nontriv=[f for f in full if not (f[0]==J+2 and f[1]==0 and int(f[3])>=20)]
    return nu,other,max(nhs),neq,Gam,og,tested,raw,len(nontriv),nontriv[:3]
for J in range(21,2,-1):
    for which in 'UL':
        res=conf(J,which,int(sys.argv[1]))
        if res is None: print(f"J={J} {which}: point is even, not a cofactor point"); continue
        nu,other,mx,neq,Gam,og,tested,raw,nn,ex=res
        print(f"J={J} {which}=-1 nu={nu} other={other} Gamma={Gam} other_grade_at_-1={og} | limit: tested={tested} reach={raw} candidates={nn} {ex} | finite V<={sys.argv[1]}: max nh={mx} L!=U always={neq}",flush=True)
