# Link 9B+1 ~ 9B-1 by ONE helper (root = endpoint after hop 1, target = endpoint of 9B-1). Dunce11. usage: node D maxsubs
import json,sys,math,collections,time
sys.path.insert(0,"<repo>/work/dunce11"); from loops import *
from search2 import cls,SUBS
nd=int(sys.argv[1]); DEPTH=int(sys.argv[2]); MAXS=int(sys.argv[3])
node=N[nd]; b0,M=SUBS[str(nd)]['cell']
subs=[x for x in SUBS[str(nd)]['subs'] if 'foot' in x[2]]; subs.sort(key=lambda x:x[1])
tot=sum(Fr(M,x[1]) for x in subs); t0=time.time(); agg=collections.Counter(); cov=0
for (f0,MF,kinds) in subs[:MAXS]:
    F=(f0,MF); u0=(f0-b0)//M; st=MF//M; sts=states(nd,u0,st); share=float(Fr(M,MF)/tot); cov+=share
    if sts[1]==sts[-1]: agg['already merged (only hop 1)']+=share; continue
    hits=[]; nn=0; stack=[(sts[1],0)]; lim=MF<<40; cheapseen=collections.Counter()
    while stack:
        (c,s),d=stack.pop(); nn+=1
        if d>0 and s%576==0:
            cand=[]
            if c%288==82: cand.append(((c,s),False))
            if c%2592==737 and s%5184==0: cand.append((((c+1)//9,s//9),True))
            for X,back in cand:
                k=cls(X)
                if k is None: continue
                if k in('Foot1','M5') or k.startswith('F5'): cheapseen[k]+=1
                j=v(X[1],2); ex=endpoint(X if back else upper(X),j)
                if ex==sts[-1]: hits.append((X,back,k,math.log2(X[1]/MF)))
        if d<DEPTH and s<lim:
            stack.append(((2*c,2*s),d+1))
            if c%3==2 and s%3==0: stack.append((((2*c-1)//3,2*s//3),d+1))
    ch=[h for h in hits if h[2] in('Foot1','M5') or h[2].startswith('F5')]
    agg['cheap link' if ch else 'own-one link only' if hits else 'no one-helper link']+=share
    print('F=%d+2^%d*3^%d z share %.3f tree %d cheap-class points seen %s links %d cheap %d %s [%.0fs]'%(f0,v(MF,2),v(MF,3),share,nn,dict(cheapseen),len(hits),len(ch),[(h[0][0],v(h[0][1],2),v(h[0][1],3),h[1],h[2],round(h[3],1)) for h in (ch or hits)[:2]],time.time()-t0),flush=True)
print('SUMMARY node',nd,'covered %.3f'%cov,{k:round(x,3) for k,x in agg.items()})
