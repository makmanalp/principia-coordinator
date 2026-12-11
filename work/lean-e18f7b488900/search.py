import json, sys
from multiprocessing import Pool
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def chain_end(A,D):
    s=0
    while D%2==0:
        if A%2==0: A//=2; D//=2
        else: A=(3*A+1)//2; D=3*D//2
        s+=1
    return A,D,s
def tree(A,D,depth):
    out=[]; frontier=[(A,D)]
    for d in range(1,depth+1):
        nf=[]
        for (a,dd) in frontier:
            nf.append((2*a,2*dd))
            if dd%3==0 and (2*a-1)%3==0 and ((2*a-1)//3)%2==1:
                nf.append(((2*a-1)//3,2*dd//3))
        frontier=nf
        out.extend((a,dd,d) for a,dd in nf)
    return out
def solve(k0, depths=(30,34,38,42,46)):
    B0=10+144*k0
    EB=chain_end(B0,144*19683); EU=chain_end(9*B0-1,1296*19683)
    assert EB[2]==4 and EU[2]==4
    for L in depths:
        left={}
        for (X,Dx,a1) in tree(EB[0],EB[1],L):
            if a1>=2 and X%4==3:
                e=chain_end(16*X+15,16*Dx)
                assert e[2]==a1+4
                key=(e[0],e[1])
                if key not in left or left[key][1]>a1: left[key]=(X,a1,Dx>>a1)
        best=None
        for (w,Dw,y) in tree(EU[0],EU[1],L):
            if y>=6 and w%64==63:
                x2=(w-15)//16; D2=Dw//16
                e=chain_end(x2,D2); assert e[2]==y-4
                key=(e[0],e[1])
                if key in left:
                    X,a1,q1=left[key]
                    cost=a1+y
                    if best is None or cost<best[0]:
                        best=(cost,(k0,X,a1,q1,x2,y-4,D2>>(y-4)))
        if best: return best[1]
    return (k0,None)
if __name__=='__main__':
    unc=json.load(open('nine.json'))['unc']
    if len(sys.argv)>1: unc=unc[:int(sys.argv[1])]
    with Pool(2) as p: res=p.map(solve,unc,chunksize=8)
    json.dump(res,open('two.json','w'))
    print(sum(1 for r in res if r[1] is None),'failed of',len(res))
