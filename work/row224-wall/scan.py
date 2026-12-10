import sys,importlib.util
from fractions import Fraction
spec = importlib.util.spec_from_file_location("tree","<repo>/work/row224-low/treelib.py")
T = importlib.util.module_from_spec(spec); spec.loader.exec_module(T)
def scan(J,which,y,V0,V1,cap):
    cL,oL=T.run(20,J+2); cU,oU=T.run(179,J+2); oU+=2
    y=Fraction(y)
    nstar=(y-cL)/3**oL if which=='L' else (y-cU)/3**oU
    r9=[r for r in range(9) if (pow(2,J,9)*r)%9==2][0]
    s=''; nhs=[]
    for V in range(V0,V1+1):
        M2=1<<(V+1)
        r2=nstar.numerator*pow(nstar.denominator,-1,M2)%M2
        r=(r2+M2*((r9-r2)*pow(M2,-1,9)%9))%(9*M2)
        A=J+3+V;B0=20+(1<<(J+2))*r
        L=T.run(B0,A);L=(L[0],L[1]+2);U=T.run(9*B0-1,A);U=(U[0],U[1]+4)
        ch,n=T.close(J,r,V,cap)
        s+= 'C' if ch is not None else ('x' if n<0 else '?')
        nhs.append("%d/%d"%(len(T.helpers(L[0],L[1],B0,A)),len(T.helpers(U[0],U[1],B0,A))))
    print("J=%d %s=%s other=%s V%d..%d %s  nh(L/U): %s"%(J,which,y,(cU+3**oU*nstar) if which=='L' else (cL+3**oL*nstar),V0,V1,s,' '.join(nhs[-6:])),flush=True)
if __name__=="__main__":
    cap=int(sys.argv[1])
    for J in [int(x) for x in sys.argv[2].split(',')]:
        for which in 'UL':
            scan(J,which,-1,2,22,cap)
