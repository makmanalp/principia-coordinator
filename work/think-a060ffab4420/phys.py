"""Other requests at the 2-adic limit point B* of a gate-free request-0 class.
rays.json = the 18,822 (sourceBase, sourceStride, parentBase, parentStride) of paperRequests
(decoded from the landed TriplingMersenneSupport by work/think-87a472c3645e/rays.py)."""
import json,sys
from fractions import Fraction as Fr
rays=[tuple(r) for r in json.load(open('../think-87a472c3645e/rays.json'))]
def v(p,x):
    k=0
    while x%p==0: x//=p; k+=1
    return k
def T(x):
    return x/2 if x.numerator%2==0 else (3*x+1)/2
def fate(x,maxm=4000):
    """x in Q with odd denominator. first m with 3^o<2^m ('dead',m) else ('cycle',m) when the orbit repeats"""
    seen={}; o=0
    for m in range(1,maxm):
        if x.numerator%2: o+=1
        x=T(x)
        if 3**o<2**m: return ('dead',m,x)
        if x in seen: return ('cycle',m,x)
        seen[x]=m
    return ('long',maxm,x)
def mod2(x,k):  # rational with odd denominator mod 2^k
    return x.numerator*pow(x.denominator,-1,2**k)%2**k
def scan(Bs,c3,E3=14,verbose=True):
    out=[]
    for idx,(sb,ss,pb,ps) in enumerate(rays):
        a,b=v(2,ps),v(3,ps)
        assert ps==2**a*3**b
        if mod2(Bs,a)!=pb%2**a: continue
        if (c3-pb)%3**b: continue
        x=sb+Fr(ss,ps)*(Bs-pb)
        assert x.denominator%2==1
        f=fate(x)
        out.append((idx,(sb,ss,pb,ps),x,f[0],f[1]))
    return out
if __name__=="__main__":
    Bs=Fr(int(sys.argv[1]),int(sys.argv[2]))
    import random
    random.seed(1)
    print("B*",Bs,"request-0 source",4*Bs-1,fate(4*Bs-1)[:2])
    best=None
    for trial in range(int(sys.argv[3])):
        c3=1+9*random.randrange(3**12) if trial else 1+9*0
        res=scan(Bs,c3)
        live=[r for r in res if r[3]!='dead']
        if best is None or len(live)<len(best[2]): best=(c3,res,live)
        if trial<5: print("c3=%d mod 3^14: compatible rays %d, not dead %d, max dead clock %d"%(c3,len(res),len(live),max([r[4] for r in res if r[3]=='dead'] or [0])))
    c3,res,live=best
    print("best c3",c3,"compatible",len(res),"not dead",[(r[0],r[3],r[4],str(r[2])) for r in live][:12])
