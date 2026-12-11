# Two-hop replacements of hop 1 (own-one helpers, sparse), meet in the middle. Dunce11. usage: search3.py node D maxsubs minlr
import json,sys,math,collections,time
sys.path.insert(0,"<repo>/work/dunce11"); from loops import *
from search2 import cls,SUBS
nd=int(sys.argv[1]); DEPTH=int(sys.argv[2]); MAXS=int(sys.argv[3]); MINLR=float(sys.argv[4])
node=N[nd]; b0,M=SUBS[str(nd)]['cell']; fee=node['fee']
subs=[x for x in SUBS[str(nd)]['subs'] if 'foot' in x[2]]; subs.sort(key=lambda x:x[1])
tot=sum(Fr(M,x[1]) for x in subs)
def tree(root,lim):
    stack=[(root,0)]
    while stack:
        (c,s),d=stack.pop()
        if d>0 and s%576==0:
            if c%288==82: yield (c,s),True      # node is the helper itself
            if c%2592==737 and s%5184==0: yield ((c+1)//9,s//9),False   # node is upper(helper)
        if d<DEPTH and s<lim:
            stack.append(((2*c,2*s),d+1))
            if c%3==2 and s%3==0: stack.append((((2*c-1)//3,2*s//3),d+1))
res=[]; t0=time.time(); done=0
for (f0,MF,kinds) in subs:
    F=(f0,MF); u0=(f0-b0)//M; st=MF//M
    sts=states(nd,u0,st); pat=shortest(sts)
    if 1 not in pat: continue
    if done>=MAXS: break
    done+=1
    g=node['edges'][0][0]; c1=(g[0]+g[1]*u0,g[1]*st)
    def ok(X): return X!=c1 and X!=F and X[1]<=fee*MF and X[0]<=fee*f0 and X[1]>=MF*2**MINLR and cls(X) in('1','Foot1')
    fw={}
    for X,low in tree(sts[0],MF<<34):
        if not ok(X): continue
        j=v(X[1],2); ex=endpoint(upper(X) if low else X,j)   # entered on the arm in the tree, left on the other
        if ex==sts[0]: continue
        if ex not in fw or fw[ex][0][1]<X[1]: fw[ex]=(X,not low)   # back = entered on upper arm
    best=None; nb=0
    lastk={}
    for k in range(1,len(sts)): lastk[sts[k]]=k
    for stt,k in lastk.items():
        if stt==sts[0]: continue
        for Y,low in tree(stt,MF<<34):
            if not ok(Y): continue
            j=v(Y[1],2); en=endpoint(upper(Y) if low else Y,j)   # exit arm is in the tree; entry on the other
            nb+=1
            if en in fw:
                X,xb=fw[en]
                if X==Y: continue
                sc=min(X[1],Y[1])
                if best is None or sc>best[0]: best=(sc,X,xb,Y,low,k)   # Y back iff its exit arm is the lower arm
    share=float(Fr(M,MF)/tot)
    if best:
        sc,X,xb,Y,yb,k=best; rest=[k+x for x in shortest(sts[k:])]
        print('F=%d+2^%d*3^%d z share %.3f old %s | fw %d bw %d | X=%d+2^%d*3^%d z back=%s lr %.1f %s ; Y=%d+2^%d*3^%d z back=%s lr %.1f %s -> state %d rest %s [%.0fs]'%(f0,v(MF,2),v(MF,3),share,pat,len(fw),nb,X[0],v(X[1],2),v(X[1],3),xb,math.log2(X[1]/MF),cls(X),Y[0],v(Y[1],2),v(Y[1],3),yb,math.log2(Y[1]/MF),cls(Y),k,rest,time.time()-t0),flush=True)
        res.append(dict(F=F,share=share,pat=pat,X=X,xb=xb,Y=Y,yb=yb,k=k,rest=rest))
    else:
        print('F=%d+2^%d*3^%d z share %.3f old %s | fw %d bw %d | none [%.0fs]'%(f0,v(MF,2),v(MF,3),share,pat,len(fw),nb,time.time()-t0),flush=True)
        res.append(dict(F=F,share=share,pat=pat,X=None))
json.dump(res,open('res3_%d_%d.json'%(nd,DEPTH),'w'))
print('DONE')
