import sys,json
from fractions import Fraction as F
sys.path.insert(0,'.')
from ub import search,helpers
thr=F(sys.argv[1]); L=int(sys.argv[2]); S=int(sys.argv[3]); q=int(sys.argv[4]); mx=int(sys.argv[5]) if len(sys.argv)>5 else 20000
cap=max(64,int(thr)*4)
todo=[(r,3**q) for r in range(3**q)]
found=[]
for s in range(S+1):
    nxt=[]; cov=0; kinds={}
    for r,M in todo:
        A0=(91+288*r,288*M)
        ok,info=search(A0,None,thr,L,cap,maxnodes=mx)
        if ok:
            cov+=1
            hs=helpers(info,A0); usesint=any(l[0][0]=='via ONE' for l in info)
            key=('int' if usesint else 'merge')+('+'+'+'.join(sorted(set('%d:%s@%s'%(h[0],h[1][1],h[2]) for h in hs))) if hs else '')
            kinds[key]=kinds.get(key,0)+1
            found.append((r,M,key,''.join(l[0][0][0] for l in info),[(h[3],h[4]) for h in hs]))
        else:
            M2=M//3**q
            for j in (0,1):
                rr=next(x for x in range(r%M, 2*M, 1) if x%M==r%M and (x//1)%(2*M2)==(r%M2)+j*M2) if False else None
                # CRT: new residue mod 2M with same residue mod M, choose both lifts
                nxt.append((r+j*M,2*M))
    print('depth',s,'classes',len(todo),'covered',cov,'open density',len(nxt)/2/(3**q*2**s), dict(sorted(kinds.items(),key=lambda kv:-kv[1])[:10])); sys.stdout.flush()
    todo=nxt
    if not todo: break
json.dump(found,open('tree_%s_%d_%d_%d.json'%(str(thr).replace('/','_'),L,S,q),'w'))
