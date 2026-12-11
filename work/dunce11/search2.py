# One-hop replacements for hop 1 on Foot subclasses that still need it. Dunce11.  usage: search2.py node D maxsubs
import json,sys,math,collections,time
sys.path.insert(0,"<repo>/work/dunce11"); from loops import *
S='<scratch>/'
KC=json.load(open(S+'d8kc.json')); D0=json.load(open(S+'g20/data.json'))
SUBS=json.load(open('subs.json'))
foot=collections.defaultdict(set)
for bk in D0['Row314FootRank.CompanionBook']:
    for c,s in bk[1]: foot[s].add(c%s)
floor={}
for key in ['ji','ds','vl','leg','cal','img']:
    for c,s in KC[key]: floor.setdefault(s,{}).setdefault(c%s,key)
def cls(X):
    c,s=X
    if c%2304==2098 and s%2304==0:
        for S_,R in floor.items():
            if s%S_==0 and c%S_ in R: return 'F5:'+R[c%S_]
        for S_,R in foot.items():
            if s%S_==0 and c%S_ in R: return 'M5'
        return '5'
    if c%576==82 and s%576==0:
        for S_,R in foot.items():
            if s%S_==0 and c%S_ in R: return 'Foot1'
        return '1'
    return None
if __name__=="__main__": nd=int(sys.argv[1]); DEPTH=int(sys.argv[2]); MAXS=int(sys.argv[3])
else: nd=87; DEPTH=0; MAXS=0
node=N[nd]; b0,M=SUBS[str(nd)]['cell']; fee=node['fee']
subs=[x for x in SUBS[str(nd)]['subs'] if 'foot' in x[2]]
subs.sort(key=lambda x:x[1])
tot=sum(Fr(M,x[1]) for x in subs)
res=[]; t0=time.time(); done=0
for (f0,MF,kinds) in subs:
    F=(f0,MF); a=v(MF,2); u0=(f0-b0)//M; st=MF//M
    sts=states(nd,u0,st); pat=shortest(sts)
    if 1 not in pat: continue
    if done>=MAXS: break
    done+=1
    targets={}
    for k in range(1,len(sts)): targets[sts[k]]=k   # last index with that state
    g=node['edges'][0][0]; c1=(g[0]+g[1]*u0,g[1]*st)
    hits=[]; nn=0; stack=[(sts[0],0)]; lim=MF<<36
    while stack:
        (c,s),d=stack.pop(); nn+=1
        if d>0 and s%576==0:
            cand=[]
            if c%288==82: cand.append(((c,s),False))
            if c%2592==737 and s%5184==0: cand.append((((c+1)//9,s//9),True))
            for X,back in cand:
                if X==c1 or X==F: continue
                k=cls(X)
                if k is None: continue
                j=v(X[1],2)
                ex=endpoint(X if back else upper(X),j)
                tg=targets.get(ex)
                if tg is not None and ex!=sts[0]:
                    rest=[tg+x for x in shortest(sts[tg:])]
                    hits.append(dict(X=X,back=back,clock=j,cls=k,k=tg,rest=rest,lr=math.log2(X[1]/MF),infee=(X[1]<=fee*MF and X[0]<=fee*f0)))
        if d<DEPTH and s<lim:
            stack.append(((2*c,2*s),d+1))
            if c%3==2 and s%3==0: stack.append((((2*c-1)//3,2*s//3),d+1))
    share=float(Fr(M,MF)/tot)
    res.append(dict(F=F,share=share,pat=pat,c1=c1,hits=hits,nodes=nn))
    own=[h for h in hits if h['cls'] in('1','Foot1')]
    best=max(own,key=lambda h:(h['infee'],h['lr'])) if own else None
    ch=[h for h in hits if h['cls'] in('Foot1','M5') or h['cls'].startswith('F5')]
    print('F=%d+2^%d*3^%d z share %.3f old %s | hits %d cheapcls %d | best own-one: %s  [%.0fs]'%(f0,a,v(MF,3),share,pat,len(hits),len(ch),best and ('X=%d+2^%d*3^%d z back=%s -> state %d rest %s lr %.1f infee %s cls %s'%(best['X'][0],best['clock'],v(best['X'][1],3),best['back'],best['k'],best['rest'],best['lr'],best['infee'],best['cls'])),time.time()-t0),flush=True)
    for h in ch: print('    CHEAPCLS %s X=%d+2^%d*3^%d z back=%s -> state %d rest %s lr %.1f'%(h['cls'],h['X'][0],h['clock'],v(h['X'][1],3),h['back'],h['k'],h['rest'],h['lr']),flush=True)
json.dump(res,open('res2_%d_%d.json'%(nd,DEPTH),'w'))
print('DONE')
