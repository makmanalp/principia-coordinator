import sys, json, random
sys.path.insert(0,'<repo>/work/footprints')
from lib2 import *
from fractions import Fraction as Fr
random.seed(5)
BALLS=[(509778,3**12),(1218366,3**13),(2502526,3**14),(9649223,3**15),(3344935,3**15),(31090187,3**17)]
out=json.load(open(sys.argv[1]))
def crt(a,m,b,n):  # x=a mod m, x=b mod n coprime
    return (a+m*((b-a)*pow(m,-1,n)%n))%(m*n)
def members(k,cnt):
    res=[]
    h0=(-2*pow(3,-1,2**k))%2**k
    for bi,(r,M) in enumerate(BALLS):
        for _ in range(cnt):
            x=crt(h0,2**k,r,M)+2**k*M*random.randrange(1,10**6)
            res.append((bi,x))
    return res
KS=int(sys.argv[2]) if len(sys.argv)>2 else 0
rows=[]
for x in out:
    K,typ,tcl,e,m,n,Sx,lr,i1,j1,i2,j2=x
    if K>int(sys.argv[3]): break
    k=max(K,KS)
    tot=ok=fl=liv=0; perball={}
    for bi,h in members(k,12):
        hc=Fr(m,3**e)+Fr(2**n,1)*Fr(3)**(-Sx-1)*(3*h+2) if n>=0 else Fr(m,3**e)+Fr(1,2**-n)*Fr(3)**(-Sx-1)*(3*h+2)
        if hc.denominator!=1 or hc<=0: continue
        hc=int(hc); B=parent(h); c=parent(hc)
        tot+=1
        if typ=='S': good = Tk(B,i1)==Tk(c,j1) and Tk(9*B-1,i2)==Tk(9*c-1,j2)
        else: good = Tk(9*B-1,i1)==Tk(c,j1) and Tk(B,i2)==Tk(9*c-1,j2)
        ok+=good
        f = FloorS(c) and Open(hc) and pexp(hc)==0
        fl+=f
        if f and good: perball[bi]=perball.get(bi,0)+1
    rows.append((x,tot,ok,fl,perball))
    if fl: print(x,'int',tot,'meet',ok,'floor',fl,perball,flush=True)
print('tested',len(rows),'meets-all',sum(1 for r in rows if r[1] and r[1]==r[2]),'integral-some',sum(1 for r in rows if r[1]))
bad=[r for r in rows if r[1] and r[1]!=r[2]]
print('meet failures',len(bad),bad[:3])
