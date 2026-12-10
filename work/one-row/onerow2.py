#!/usr/bin/env python3
"""One-row relative cover search with a word library.
Usage: onerow2.py TARGET ALLOWED OUT.tsv NP SECONDS N0 [A C]   (env RESUME=<prefix> to continue from <prefix>.ck/.open)
Per level: every child cell (2-split and 3-split) is first tested against the library of word pairs found so far (exact
replay of the letters with the same validity rules as the search); the split with more library hits is chosen
(tie: 2-split iff val2 <= A*val3 + C); remaining children are searched (bidirectional best-first, N0 pops per side).
Output format and gate rules are those of relsearch_ex.py / patch.py; verify with check_rel2.py."""
import sys, heapq, os, time
from multiprocessing import Pool
from classify import CL as ROWS, PR as PROF
OWN=sys.argv[1]; ALLOWED=[x for x in sys.argv[2].split(',') if x]; OUT=sys.argv[3]; NP=int(sys.argv[4]); TLIM=float(sys.argv[5]); N0=int(sys.argv[6])
TA=float(sys.argv[7]) if len(sys.argv)>7 else 1.6; TC=float(sys.argv[8]) if len(sys.argv)>8 else 3
Gg,Gd,GD=PROF[OWN]; OR,OM=ROWS[OWN]; CLS=[ROWS[n] for n in ALLOWED]
KMAX,AMAX,BMAX=1<<20,30,16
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
def starts(cell):
    k0,M=cell; B0,Bs=OR+OM*k0,OM*M
    return B0,Bs,[(B0>>Gd,Bs>>Gd),((3**GD*(B0>>Gd)-1)>>Gg,(3**GD*(Bs>>Gd))>>Gg)]
def run(a,s,w,B0,Bs):
    for L in w:
        if L=='D': a,s=2*a,2*s
        elif L=='H':
            if s%2 or a%2: return None
            a,s=a//2,s//2
        elif L=='O':
            if s%2 or a%2==0: return None
            a,s=(3*a+1)//2,3*s//2
        elif L=='I':
            if s%3 or a%3!=2: return None
            a,s=(2*a-1)//3,2*s//3
        elif L=='G':
            if s%9 or a%9!=1 or not ok_gate(a,s,B0,Bs): return None
            a,s=9*a-1,9*s
        else:
            if s%81 or a%9!=8 or not ok_gate((a+1)//9,s//9,B0,Bs): return None
            a,s=(a+1)//9,s//9
    return a,s
LIB=[]
def init(lib):
    global LIB; LIB=lib; os.nice(10)
def libcheck(cell):
    B0,Bs,st=starts(cell)
    for wu,wv in LIB:
        e=run(st[0][0],st[0][1],wu,B0,Bs)
        if e is not None and e==run(st[1][0],st[1][1],wv,B0,Bs): return cell,(wu,wv)
    return cell,None
def search(cell):
    B0,Bs,st=starts(cell); N=N0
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
    T0=time.time(); done=[]; stuck=[]; hits={}
    R=os.environ.get('RESUME'); open_=[(0,1)]; lev=0; old=[]
    if R:
        for l in open(R+'.ck'):
            k0,M,wu,wv=l.split(); old.append(((int(k0),int(M)),(wu.strip('-'),wv.strip('-'))))
        for l in open(R+'.open'):
            if l.startswith('LEVEL'): lev=int(l.split()[1]); open_=[]
            elif l.strip(): open_.append(tuple(map(int,l.split())))
    ck=open(OUT+'.ck','w'); op=open(OUT+'.open','w')
    def rec(c,r):
        done.append((c,r)); hits[r]=hits.get(r,0)+1; ck.write('%d\t%d\t%s\t%s\n'%(c[0],c[1],r[0] or '-',r[1] or '-')); ck.flush()
    for c,r in old: rec(c,r)
    op.write('LEVEL %d\n'%lev+''.join('%d\t%d\n'%c for c in open_)); op.flush()
    print('start level',lev,len(done),'done',len(open_),'open','lib',len(hits),flush=True)
    to=False
    while open_ and not to:
        lib=sorted(hits,key=lambda w:-hits[w])[:1500]
        kids={}
        for k0,M in open_:
            kids[(k0,M)]=([(k0+i*M,2*M) for i in range(2)] if val(M,2)<AMAX else None,[(k0+i*M,3*M) for i in range(3)] if val(M,3)<BMAX else None)
        with Pool(NP,initializer=init,initargs=(lib,)) as pool:
            res=dict(pool.imap_unordered(libcheck,[c for c2,c3 in kids.values() for cc in (c2,c3) if cc for c in cc],chunksize=64))
            nl=sum(r is not None for r in res.values())
            ADAPT=os.environ.get('ADAPT')
            def choose():
                chosen={}
                for (k0,M),(c2,c3) in kids.items():
                    if not (c2 or c3):
                        if (k0,M) not in stuck: stuck.append((k0,M))
                        continue
                    f2=sum(res[c] is not None for c in c2)/2 if c2 else -1
                    f3=sum(res[c] is not None for c in c3)/3 if c3 else -1
                    if ADAPT and c2 and c3:  # fewest open children; tie: 2-split
                        o2=sum(res[c] is None for c in c2); o3=sum(res[c] is None for c in c3)
                        chosen[(k0,M)]=c2 if o2<=o3 else c3
                    else:
                        chosen[(k0,M)]=(c2 if (f2>f3 or (f2==f3 and val(M,2)<=TA*val(M,3)+TC)) else c3) if (c2 and c3) else (c2 or c3)
                return chosen
            if ADAPT: todo=[c for c,r in res.items() if r is None]
            else: todo=[c for ch in choose().values() for c in ch if res[c] is None]
            ns=0
            for c,r in pool.imap_unordered(search,todo,chunksize=1):
                res[c]=r; ns+=r is not None
                if time.time()-T0>TLIM: to=True; break
            if to: print('TIMEOUT in level',lev+1,'; open list of level',lev,'stands',flush=True); pool.terminate(); break
            chosen=choose()
        nxt=[]; nlu=0
        for p,ch in chosen.items():
            for c in ch:
                if res[c] is not None: rec(c,res[c])
                else: nxt.append(c)
        open_=nxt; lev+=1; md=max([val(M,2)+val(M,3) for _,M in open_],default=0)
        print('level',lev,len(done),'done',len(open_),'open','density %.6f'%sum(1/M for _,M in open_),'searched',len(todo),'found',ns,'libhits(all kids)',nl,'lib',len(hits),'stuck',len(stuck),'maxdepth',md,'t=%d'%(time.time()-T0),flush=True)
        op.write('LEVEL %d\n'%lev+''.join('%d\t%d\n'%c for c in open_)); op.flush()
    if stuck or open_: print('INCOMPLETE; stuck',len(stuck),'open',len(open_)); sys.exit(1)
    with open(OUT,'w') as f:
        f.write('# target %s allowed %s\n# columns: k0 M word_from_u word_from_v ; B = r + m*k, k = k0 + M*t, t >= 0\n'%(OWN,','.join(sorted(ALLOWED))))
        for (k0,M),(wu,wv) in sorted(done,key=lambda r:(r[0][1],r[0][0])): f.write('%d\t%d\t%s\t%s\n'%(k0,M,wu or '-',wv or '-'))
    print('WROTE',OUT,len(done))
