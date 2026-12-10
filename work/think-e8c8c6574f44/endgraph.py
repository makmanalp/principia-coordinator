# Two-sided end-graph search under Low (unsplit grammar, helpers of any size).
# form (a,p,q) = a + 2^p 3^q j, all integers j>=0.  END = forward uniform shortcut image with p=0.
import sys, heapq, time
def end(a,p,q):
    while p>0:
        if a&1: a=(3*a+1)>>1; q+=1
        else: a>>=1
        p-=1
    return (a,q)
def low_parent(a,p,q):
    # c = a + 2^p3^q j is a Low parent for every j
    if a%144!=10 or p<4 or q<2 or a<=0: return False
    f0=(27*a+2)>>4
    if f0&1: return p>=5
    return f0%8==4 and p>=7
def search(S,Tg,Cmax,gcost=1,maxnodes=10**9,verbose=True):
    # S,Tg forms (a,p,q).  Dijkstra over ends; cost = #D letters (+gcost per gate)
    sides=[{},{}]   # end -> (cost, parent_end, via)
    heaps=[[],[]]
    for s,F in enumerate((S,Tg)):
        e=end(*F); sides[s][e]=(0,None,('start',F)); heapq.heappush(heaps[s],(0,e))
    if end(*S)==end(*Tg): return ('same end',)
    nodes=0; t0=time.time(); done=[set(),set()]
    while heaps[0] or heaps[1]:
        s = 0 if (heaps[0] and (not heaps[1] or heaps[0][0][0]<=heaps[1][0][0])) else 1
        c0,e=heapq.heappop(heaps[s])
        if e in done[s]: continue
        done[s].add(e)
        # DFS the backward tree of e with D budget Cmax-c0
        stack=[(e[0],0,e[1])]
        while stack:
            a,p,q=stack.pop(); nodes+=1
            # gates
            nb=None
            if low_parent(a,p,q): nb=((9*a-1,p,q+2),('g',(a,p,q)))
            elif q>=4 and a%1296==89 and low_parent((a+1)//9,p,q-2): nb=(((a+1)//9,p,q-2),('G',(a,p,q)))
            if nb:
                e2=end(*nb[0]); c2=c0+p+gcost
                if e2 not in sides[s] or sides[s][e2][0]>c2:
                    if e2 not in done[s]:
                        sides[s][e2]=(c2,e,nb[1]); heapq.heappush(heaps[s],(c2,e2))
                    if e2 in sides[1-s]:
                        return ('FOUND',s,e2,sides,nodes)
            if c0+p<Cmax:
                stack.append((2*a,p+1,q))
                if q>=1 and a%3==2: stack.append(((2*a-1)//3,p+1,q-1))
        if nodes>maxnodes: break
    return ('none',Cmax,nodes,len(sides[0]),len(sides[1]),round(time.time()-t0,1))
def chain(sides,s,e):
    out=[]
    while e is not None:
        c,par,via=sides[s][e]; out.append((e,c,via)); e=par
    return out
if __name__=="__main__":
    mode=sys.argv[1]; Cs=[int(x) for x in sys.argv[2].split(',')]
    if mode=='U':     # sanity: rediscover Theorem U on H>=7: 6f-1 vs f, f=128(40+243j)
        S=(6*128*40-1,8,6); Tg=(40,0,5)
    elif mode=='L':   # lower arm, H>=7: t+1 vs t, t=640+3888j
        S=(641,4,5); Tg=(640,4,5)
    elif mode=='L7':  # exact height 7: j odd: m=283+486i ; 3m vs m
        S=(641+3888,5,5); Tg=(640+3888,5,5)
    elif mode.startswith('H'):  # exact height H: 1+f/8 vs w, f=2^H w, w=w0+486 i odd
        H=int(mode[1:]); w0=(17*pow(2,-H,243))%243
        if w0%2==0: w0+=243
        S=(1+(w0<<(H-3)),H-3+1,5); Tg=(w0,1,5)
    elif mode=='3w':  # ternary scaling at H=7: 3w vs w, w=283+486i
        S=(849,1,6); Tg=(283,1,5)
    for C in Cs:
        r=search(S,Tg,C)
        if r[0]=='FOUND':
            _,s,e2,sides,nodes=r
            print('FOUND C',C,'nodes',nodes,'meet end',e2,flush=True)
            for ss in (0,1):
                print(' side',ss)
                for row in chain(sides,ss,e2): print('   ',row)
            break
        print(r,flush=True)
