# First-link helpers into LowDonors Floor classes (and img127 as 2-adic class 818 mod 1024 handled in link1).
import json,sys,time
from fractions import Fraction as F
D=json.load(open('<repo>/work/footprints/donors.json'))
def vp(n,p):
    e=0
    while n%p==0: n//=p; e+=1
    return e
balls=[(95159, 11), (3629481, 14), (4082501, 15), (6760608, 15), (88087904, 17)]
LOW=set(map(tuple,D['ExtraCheap']+D['InteriorDonors']))
cls=set()
for S,C in LOW:
    a,b=vp(S,2),vp(S,3)
    if a<8: continue
    if C%256!=50: continue
    M3=3**b; r3=C%M3
    if b<2:
        if (r3-1)%M3: continue
        b=2; r3=1
    elif r3%9!=1: continue
    cls.add((a,C%(1<<a),b,r3))
cls=sorted(cls); print('low comp5 classes',len(cls),'3-exps',sorted({c[2] for c in cls}),flush=True)
def evens_to_m1(x,E):
    # x Fraction; True if reaches -1 with exactly E evens (first arrival)
    e=0
    for _ in range(600):
        if x==-1: return e==E
        if x>-1: return False
        if x.numerator%2==0:
            e+=1
            if e>E: return False
            x=x/2
        else: x=(3*x+1)/2
    return False
SM=int(sys.argv[1]); t0=time.time(); hits=[]; sim=0
out=open('link2.progress','w')
for s in range(2,SM+1):
    for typ in ('c','9c-1'):
        E=5
        while True:
            E+=1
            n=E-10+s if typ=='c' else E-12+s
            if (2**n if n>=0 else 0)>=3**s: break
            den=3**(s-2)
            bound=(2**E)*den if typ=='c' else ((2**E+1)*den)//9
            for A,rho,b,r3 in cls:
                M=1<<A
                P0=(rho*den)%M - M      # negative rep
                P=P0
                while -P<=bound:
                    c10=F(P,den)
                    if c10.denominator==den or True:
                        x=c10 if typ=='c' else 9*c10-1
                        sim+=1
                        if evens_to_m1(x,E):
                            # covered caller class: P + 2^(n+10) v = den*r3 mod den*3^b
                            Mod=den*3**b
                            v=((den*r3-P)*pow(2,-(n+10),Mod))%Mod
                            okv=(v%9==4) if Mod%9==0 else True
                            rel=[]
                            for tau,m in balls:
                                vv=9*tau+4; mm=3**(m+2)
                                g=min(Mod,mm)
                                if (v-vv)%g==0: rel.append(((tau,m),'whole' if Mod<=mm else 'sub 3^-%d'%(vp(Mod,3)-(m+2))))
                            h=(typ,s,E,n,str(c10),(A,rho,b,r3),v,vp(Mod,3),okv,rel)
                            hits.append(h); out.write(repr(h)+'\n'); out.flush()
                    P-=M
        out.write('# done s=%d typ=%s sim=%d t=%.0f\n'%(s,typ,sim,time.time()-t0)); out.flush()
        if time.time()-t0>420: out.write('# TIMECAP\n'); out.flush(); sys.exit()
out.write('# FINISHED hits=%d\n'%len(hits)); out.flush()
