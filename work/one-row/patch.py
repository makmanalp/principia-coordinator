#!/usr/bin/env python3
"""Patch a relative cover: keep cells with no gate in BAD rows, re-search the others with ALLOWED rows only.
Usage: patch.py TARGET ALLOWED(comma) SRC.tsv OUT.tsv [procs]   (checkpoint: OUT.ck)"""
import sys, heapq, os
from multiprocessing import Pool
from classify import gates, CL as ROWS, PR as PROF
OWN=sys.argv[1]; ALLOWED=sys.argv[2].split(','); SRC=sys.argv[3]; OUT=sys.argv[4]; NP=int(sys.argv[5]) if len(sys.argv)>5 else 2
Gg,Gd,GD=PROF[OWN]; OR,OM=ROWS[OWN]; CLS=[ROWS[n] for n in ALLOWED]
N0,KMAX,AMAX,BMAX=60000,1<<20,26,13
def ok_gate(c,cs,B0,Bs):
    return any(cs%m==0 and c%m==r for r,m in CLS) or (cs%OM==0 and c%OM==OR and c<B0 and cs<=Bs)
def moves(a,s,B0,Bs):
    out=[]
    if s%2==0: out.append(('H',a//2,s//2) if a%2==0 else ('O',(3*a+1)//2,3*s//2))
    out.append(('D',2*a,2*s))
    if s%3==0 and a%3==2: out.append(('I',(2*a-1)//3,2*s//3))
    if s%9==0:
        if a%9==1 and ok_gate(a,s,B0,Bs): out.append(('G',9*a-1,9*s))
        if a%9==8 and s%81==0 and ok_gate((a+1)//9,s//9,B0,Bs): out.append(('R',(a+1)//9,s//9))
    return out
def val(M,p):
    a=0
    while M%p==0: M//=p; a+=1
    return a
def search(cell):
    k0,M=cell; B0,Bs=OR+OM*k0,OM*M
    N=N0 if val(M,2)<=16 and val(M,3)<=8 else 3*N0
    st=[(B0>>Gd,Bs>>Gd),((3**GD*(B0>>Gd)-1)>>Gg,(3**GD*(Bs>>Gd))>>Gg)]
    seen=[{st[0]:None},{st[1]:None}]; heaps=[[(st[0][1],0,st[0])],[(st[1][1],0,st[1])]]; cnt=[0,0]
    def path(i,node):
        w=''
        while seen[i][node] is not None: L,node=seen[i][node]; w=L+w
        return w
    while (heaps[0] and cnt[0]<N) or (heaps[1] and cnt[1]<N):
        for i in (0,1):
            if not heaps[i] or cnt[i]>=N: continue
            _,dep,node=heapq.heappop(heaps[i]); cnt[i]+=1
            for L,a2,s2 in moves(node[0],node[1],B0,Bs):
                n2=(a2,s2)
                if s2>KMAX*Bs or n2 in seen[i]: continue
                seen[i][n2]=(L,node)
                if n2 in seen[1-i]: return cell,(path(0,n2),path(1,n2))
                heapq.heappush(heaps[i],(s2*(1+0.02*dep),dep+1,n2))
    return cell,None
if __name__=='__main__':
    os.nice(10)
    keep=[]; open0=[]
    for l in open(SRC).read().split('\n')[2:]:
        if not l.strip(): continue
        k0,M,wu,wv=l.split(); k0=int(k0); M=int(M)
        if gates(OWN,k0,M,wu,wv)<=set(ALLOWED)|{OWN}: keep.append(((k0,M),(wu.strip('-'),wv.strip('-'))))
        else: open0.append((k0,M))
    print(len(keep),'kept',len(open0),'to redo',flush=True)
    done=[]; stuck=[]; ck=open(OUT+'.ck','w')
    def rec(c,r):
        done.append((c,r)); ck.write('%d\t%d\t%s\t%s\n'%(c[0],c[1],r[0] or '-',r[1] or '-')); ck.flush()
    with Pool(NP) as pool:
        open_=[]
        for c,r in pool.imap_unordered(search,open0,chunksize=4):
            if r is not None: rec(c,r)
            else: open_.append(c)
        print(len(done),'done',len(open_),'open',flush=True)
        while open_:
            kids={}
            for k0,M in open_:
                kids[(k0,M)]=([(k0+i*M,2*M) for i in range(2)] if val(M,2)<AMAX else None,[(k0+i*M,3*M) for i in range(3)] if val(M,3)<BMAX else None)
            res=dict(pool.imap_unordered(search,[c for c2,c3 in kids.values() for cc in (c2,c3) if cc for c in cc],chunksize=2))
            nxt=[]
            for (k0,M),(c2,c3) in kids.items():
                if not (c2 or c3): stuck.append((k0,M)); print('STUCK',k0,M,flush=True); continue
                f2=sum(res[c] is not None for c in c2)/2 if c2 else -1
                f3=sum(res[c] is not None for c in c3)/3 if c3 else -1
                ch=(c2 if (f2>f3 or (f2==f3 and val(M,2)<=1.6*val(M,3)+3)) else c3) if (c2 and c3) else (c2 or c3)
                for c in ch:
                    if res[c] is not None: rec(c,res[c])
                    else: nxt.append(c)
            open_=nxt; md=max([val(M,2)+val(M,3) for _,M in open_],default=0)
            print(len(done),'done',len(open_),'open','stuck',len(stuck),'maxdepth',md,flush=True)
    if stuck: print('INCOMPLETE; stuck cells:',stuck); sys.exit(1)
    with open(OUT,'w') as f:
        f.write('# target %s allowed %s\n# columns: k0 M word_from_u word_from_v ; B = r + m*k, k = k0 + M*t, t >= 0\n'%(OWN,','.join(sorted(ALLOWED))))
        for (k0,M),(wu,wv) in sorted(keep+done,key=lambda r:(r[0][1],r[0][0])): f.write('%d\t%d\t%s\t%s\n'%(k0,M,wu or '-',wv or '-'))
    print('WROTE',OUT,len(keep)+len(done))
