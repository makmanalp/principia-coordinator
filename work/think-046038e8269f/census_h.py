# Row 224 by exact height h = v2(56+72k), B = 244+288k: share of random classes mod 2^a*27 closed by a meet word.
import sys, os, random, time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from meet import *
a=int(sys.argv[1]); N=int(sys.argv[2]); maxn=int(sys.argv[3]); out=open(sys.argv[4],'a'); hs=[int(x) for x in sys.argv[5].split(',')]
random.seed(5)
for h in hs:
    ok=tot=0; sites=[]
    while tot<N:
        k=random.getrandbits(a+10)
        if v2(56+72*k)!=h: continue
        Bs=244+288*k
        try: g=Game(-Bs,a,Bs%27,False,None,3)
        except AssertionError: continue
        r=g.search(4.0,maxn); tot+=1
        if r[0]=='meet':
            ok+=1; ns=sum(1 for p in (r[1],r[2]) for m,_,_ in p if m in 'NU'); sites.append(ns)
            print("OK",h,a,g.r0,g.tar,ns,"|",rl(r[1]),"|",rl(r[2]),file=out,flush=True)
        else: print("NO",h,a,g.r0,g.tar,file=out,flush=True)
    sites.sort()
    print(f"# FINAL row 224 height {h} a={a}: {ok}/{tot} closed (maxnodes {maxn}); median sites {sites[len(sites)//2] if sites else '-'}",file=out,flush=True)
