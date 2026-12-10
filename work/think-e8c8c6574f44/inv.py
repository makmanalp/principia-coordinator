# collect ends on both sides at budget C and compare simple statistics
import sys, heapq, collections
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from endgraph import end, low_parent
def ends_of(F,Cmax,gcost=1):
    side={}; heap=[]; e=end(*F); side[e]=0; heapq.heappush(heap,(0,e)); done=set()
    while heap:
        c0,e=heapq.heappop(heap)
        if e in done: continue
        done.add(e)
        stack=[(e[0],0,e[1])]
        while stack:
            a,p,q=stack.pop()
            nb=None
            if low_parent(a,p,q): nb=(9*a-1,p,q+2)
            elif q>=4 and a%1296==89 and low_parent((a+1)//9,p,q-2): nb=((a+1)//9,p,q-2)
            if nb:
                e2=end(*nb); c2=c0+p+gcost
                if e2 not in side or side[e2]>c2:
                    if e2 not in done: side[e2]=c2; heapq.heappush(heap,(c2,e2))
            if c0+p<Cmax:
                stack.append((2*a,p+1,q))
                if q>=1 and a%3==2: stack.append(((2*a-1)//3,p+1,q-1))
    return side
if __name__=="__main__":
    C=int(sys.argv[1])
    A=ends_of((641,4,5),C); B=ends_of((640,4,5),C)
    for name,S in (('t+1',A),('t',B)):
        print(name,len(S))
        bl=collections.Counter(min(a.bit_length()//10*10,200) for a,q in S); print(' bits',sorted(bl.items()))
        qd=collections.Counter(q for a,q in S); print(' q',sorted(qd.items()))
        for m in (2,3,4,9):
            print(' a mod',m,sorted(collections.Counter(a%m for a,q in S).items()))
        print(' smallest',sorted(S)[:12])
    print('common ends',len(set(A)&set(B)))
    # common (a mod 3^q?) : compare a mod small with q
    for m in (2,4,8,3,9,27):
        ka=collections.Counter((q,a%m) for a,q in A); kb=collections.Counter((q,a%m) for a,q in B)
        only=[k for k in ka if k not in kb]+[k for k in kb if k not in ka]
        print(' (q,a mod %d) classes: A %d B %d not shared %d'%(m,len(ka),len(kb),len(only)))
