#!/usr/bin/env python3
"""Relative affine cover search for one callback row.  Usage: python3 relsearch.py 213 224,225,235,303,313,314,325 out.tsv
Deterministic.  Output is checked by check_rel.py (independent replay)."""
import sys, heapq
from multiprocessing import Pool
ROWS={'213':(46,144),'224':(244,288),'225':(28,288),'235':(568,576),'303':(91,144),'313':(118,288),'314':(82,288),'325':(460,576),'214':(10,144)}
PROF={'213':(2,1,3),'224':(2,2,4),'225':(2,2,5),'235':(2,3,5),'303':(3,0,3),'313':(3,1,3),'314':(3,1,4),'325':(3,2,5),'214':(2,1,4)}
OWN=sys.argv[1]; ALLOWED=sys.argv[2].split(','); OUT=sys.argv[3]
Gg,Gd,GD=PROF[OWN]; OR,OM=ROWS[OWN]; CL=[ROWS[n] for n in ALLOWED]
N,KMAX,AMAX,BMAX=60000,1<<20,16,8
LOW=[(28,288),(82,288)]  # charged rows (2;2,5),(3;1,4): gates only with 152*c < B
def ok_gate(c,cs,B0,Bs):
    return any(cs%m==0 and c%m==r for r,m in CL) or (152*c<B0 and 152*cs<=Bs and any(cs%m==0 and c%m==r for r,m in LOW)) or (cs%OM==0 and c%OM==OR and c<B0 and cs<=Bs)
def moves(a,s,B0,Bs):
    out=[]
    if s%2==0: out.append(('H',a//2,s//2) if a%2==0 else ('O',(3*a+1)//2,3*s//2))
    out.append(('D',2*a,2*s))
    if s%3==0 and a%3==2: out.append(('I',(2*a-1)//3,2*s//3))
    if s%9==0:
        if a%9==1 and ok_gate(a,s,B0,Bs): out.append(('G',9*a-1,9*s))
        if a%9==8 and s%81==0 and ok_gate((a+1)//9,s//9,B0,Bs): out.append(('R',(a+1)//9,s//9))
    return out
def search(cell):
    k0,M=cell; B0,Bs=OR+OM*k0,OM*M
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
def val(M,p):
    a=0
    while M%p==0: M//=p; a+=1
    return a
if __name__=='__main__':
    done=[]; open_=[(0,1)]
    with Pool(8) as pool:
        while open_:
            kids={}
            for k0,M in open_:
                kids[(k0,M)]=([(k0+i*M,2*M) for i in range(2)] if val(M,2)<AMAX else None,[(k0+i*M,3*M) for i in range(3)] if val(M,3)<BMAX else None)
            res=dict(pool.imap_unordered(search,[c for c2,c3 in kids.values() for cc in (c2,c3) if cc for c in cc],chunksize=4))
            nxt=[]
            for (k0,M),(c2,c3) in kids.items():
                assert c2 or c3,'depth caps reached at %r'%((k0,M),)
                f2=sum(res[c] is not None for c in c2)/2 if c2 else -1
                f3=sum(res[c] is not None for c in c3)/3 if c3 else -1
                ch=(c2 if (f2>f3 or (f2==f3 and val(M,2)<=1.6*val(M,3)+3)) else c3) if (c2 and c3) else (c2 or c3)
                for c in ch:
                    if res[c] is not None: done.append((c,res[c]))
                    else: nxt.append(c)
            open_=nxt; print(len(done),'done',len(open_),'open',flush=True)
    with open(OUT,'w') as f:
        f.write('# target %s allowed %s\n# columns: k0 M word_from_u word_from_v ; B = r + m*k, k = k0 + M*t, t >= 0\n'%(OWN,','.join(sorted(ALLOWED))))
        for (k0,M),(wu,wv) in sorted(done,key=lambda r:(r[0][1],r[0][0])): f.write('%d\t%d\t%s\t%s\n'%(k0,M,wu or '-',wv or '-'))
