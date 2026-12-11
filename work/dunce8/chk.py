import sys,re
sys.path.insert(0,'<repo>/work/dunce7'); sys.path.insert(0,'<repo>/work/dunce8')
from model import *
from buy import BETA,typ,v23,selected,SEL
# 1. brute replay: Selected for beta22,beta34 and the B34 buyer, u<20000
fam={'beta22':BETA[22],'beta34':BETA[34],'buyerB34':(34410180508946866,73040694872113152)}
for nm,(b0,bs) in fam.items():
    bad=0; wit={}
    for u in range(20000):
        b=b0+bs*u; assert b%4608==946
        v=(b-946)//4608
        hit=[(a,m) for a,m in SEL if v>=a and (v-a)%m==0]
        if not hit: bad+=1
        else: wit[hit[0]]=wit.get(hit[0],0)+1
    print(nm,'not Selected among u<20000:',bad,'rays used',sorted(wit.items(),key=lambda x:-x[1])[:4])
# 2. brute: cheap six count for beta22 u<20000 by direct ray test
DON=[(g[0],g[1]) for n in USED for g in TICK[n]]; ET=[(g[0],g[1]) for (n,c,s,ns,l) in BOOK for g in booklist(ns,l)]
for nm in ('beta22','beta34','buyerB34'):
    b0,bs=fam[nm]; cnt=0
    for u in range(20000):
        b=b0+bs*u
        if any(b>=G and (b-G)%S==0 for G,S in DON+ET+SIXIM): cnt+=1
    print(nm,'CheapSix count u<20000:',cnt,cnt/20000,'model',float(dens(cheapsix(b0,bs))))
# 3. transitions out of D22(u) and gate[1]
def trans_targets(c0,cs):
    out=[]
    for (n,fc,fs,l) in REG:
        o=onray(c0,cs,fc,fs)
        if not o: continue
        cl,t0,ts=o
        for i,g in enumerate(INTL[l]):
            out.append((n,cl,i,g[0]+g[1]*t0,g[1]*ts))
    return out
for row,(b0,bs) in BETA.items():
    for (n,fc,fs,ns,l) in BOOK:
        o=onray(b0,bs,fc,fs)
        if not o: continue
        c,t0,ts=o
        for i,g in enumerate(booklist(ns,l)):
            c0=g[0]+g[1]*t0; cs=g[1]*ts
            if c0%576!=82: continue
            for (rn,cl,j,d0,ds) in trans_targets(c0,cs):
                print('row',row,'gate',i,'REG',rn,'u-class',cl,'target[%d] %d+%d*w'%(j,d0,ds),'ratio %.4g'%(ds/(cs*cl[0])),'one' if d0%576==82 else 'notone','rebooked %.4g shield %.4g'%(float(dens(rebooked(d0,ds,2))),float(dens(shield(d0,ds,2)))))
