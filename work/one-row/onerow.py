#!/usr/bin/env python3
"""One-row relative cover search.  Usage: onerow.py TARGET ALLOWED(comma) OUT.tsv NP SECONDS [N0]
Gates: any c in an ALLOWED class; own class with c<B.  Splits k-cells by 2 or 3 (caps AMAX,BMAX).
Writes OUT.ck (found cells), OUT.open (open cells per level), OUT on success.  Deterministic per cell."""
import sys, heapq, os, time
from multiprocessing import Pool
from classify import CL as ROWS, PR as PROF
OWN=sys.argv[1]; ALLOWED=[x for x in sys.argv[2].split(',') if x]; OUT=sys.argv[3]; NP=int(sys.argv[4]); TLIM=float(sys.argv[5])
N0=int(sys.argv[6]) if len(sys.argv)>6 else 30000
Gg,Gd,GD=PROF[OWN]; OR,OM=ROWS[OWN]; CLS=[ROWS[n] for n in ALLOWED]
KMAX,AMAX,BMAX=1<<20,26,13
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
    k0,M=cell; B0,Bs=OR+OM*k0,OM*M; N=N0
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
    os.nice(10); T0=time.time()
    done=[]; stuck=[]; ck=open(OUT+'.ck','w'); op=open(OUT+'.open','w')
    def rec(c,r):
        done.append((c,r)); ck.write('%d\t%d\t%s\t%s\n'%(c[0],c[1],r[0] or '-',r[1] or '-')); ck.flush()
    open_=[(0,1)]; lev=0
    if os.environ.get('RESUME'):
        R=os.environ['RESUME']
        for l in open(R+'.ck'):
            k0,M,wu,wv=l.split(); rec((int(k0),int(M)),(wu.strip('-'),wv.strip('-')))
        for l in open(R+'.open'):
            if l.startswith('LEVEL'): lev=int(l.split()[1]); open_=[]
            elif l.strip(): open_.append(tuple(map(int,l.split())))
        op.write('LEVEL %d\n'%lev+''.join('%d\t%d\n'%c for c in open_)); op.flush()
        print('resumed at level',lev,len(done),'done',len(open_),'open',flush=True)
    with Pool(NP) as pool:
        while open_:
            kids={}
            for k0,M in open_:
                kids[(k0,M)]=([(k0+i*M,2*M) for i in range(2)] if val(M,2)<AMAX else None,[(k0+i*M,3*M) for i in range(3)] if val(M,3)<BMAX else None)
            res={}; to=False
            for c,r in pool.imap_unordered(search,[c for c2,c3 in kids.values() for cc in (c2,c3) if cc for c in cc],chunksize=2):
                res[c]=r
                if time.time()-T0>TLIM: to=True; break
            if to: print('TIMEOUT in level',lev+1,'open list of level',lev,'stands',flush=True); pool.terminate(); break
            nxt=[]
            for (k0,M),(c2,c3) in kids.items():
                if not (c2 or c3): stuck.append((k0,M)); continue
                f2=sum(res[c] is not None for c in c2)/2 if c2 else -1
                f3=sum(res[c] is not None for c in c3)/3 if c3 else -1
                ch=(c2 if (f2>f3 or (f2==f3 and val(M,2)<=1.6*val(M,3)+3)) else c3) if (c2 and c3) else (c2 or c3)
                for c in ch:
                    if res[c] is not None: rec(c,res[c])
                    else: nxt.append(c)
            open_=nxt; lev+=1; md=max([val(M,2)+val(M,3) for _,M in open_],default=0)
            dens=sum(1/M for _,M in open_)
            print('level',lev,len(done),'done',len(open_),'open','density %.6f'%dens,'stuck',len(stuck),'maxdepth',md,'t=%d'%(time.time()-T0),flush=True)
            op.write('LEVEL %d\n'%lev+''.join('%d\t%d\n'%c for c in open_)); op.flush()
    if stuck or open_: print('INCOMPLETE; stuck',len(stuck),'open',len(open_)); sys.exit(1)
    with open(OUT,'w') as f:
        f.write('# target %s allowed %s\n# columns: k0 M word_from_u word_from_v ; B = r + m*k, k = k0 + M*t, t >= 0\n'%(OWN,','.join(sorted(ALLOWED))))
        for (k0,M),(wu,wv) in sorted(done,key=lambda r:(r[0][1],r[0][0])): f.write('%d\t%d\t%s\t%s\n'%(k0,M,wu or '-',wv or '-'))
    print('WROTE',OUT,len(done))
