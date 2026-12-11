import sys,json; sys.path.insert(0,'<repo>/work/footprints')
from lib2 import *
W='<repo>/work/'
book=[e for e in json.load(open(W+'think-b428e2969f08/book.json')) if e['cls']=='o1']
# exact Foot sub-progressions of each helper progression
rows=[]
for i,e in enumerate(book):
    c0,cs=e['c0'],e['cs']; subs=set()
    for S,Cs in FOOT.items():
        g=gcd(S,cs); M=S//g
        if M>4096: continue
        for C in Cs:
            if (C-c0)%g==0:
                r=((C-c0)//g*pow(cs//g,-1,M))%M if M>1 else 0
                subs.add((M,r))
    # drop subsumed
    subs=sorted(subs); keep=[]
    for M,r in subs:
        if not any(M%m==0 and r%m==q for m,q in keep): keep.append((M,r))
    for M,r in keep:
        random.seed(i*1000+M+r); tiers={}; ex=0; n=40
        for _ in range(n):
            t=r+M*random.getrandbits(120); h=e['h0']+e['hmod']*t; B=parent(h); c=c0+cs*t
            assert Foot(c) and Tk(B,e['iB'])==Tk(c,e['jc']) and Tk(9*B-1,e['k'])==Tk(9*c-1,e['l'])
            p=pexp(h); tiers[p]=tiers.get(p,0)+1; ex+=Excl2(h)
        rows.append((i,e['h0'],e['hmod'],c0,cs,M,r,tiers,ex,n,(e['iB'],e['jc'],e['k'],e['l'])))
        print(rows[-1],flush=True)
