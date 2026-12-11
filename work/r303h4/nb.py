import sys
from fractions import Fraction as F
from collections import deque
sys.path.insert(0,'.')
from ub import bottom_row,hclass,search,helpers
def nbhd(start,capslope):
    seen={start}; dq=deque([start])
    while dq:
        a,b=dq.popleft(); nb=[]
        if b%2==0: nb.append(((a//2,b//2) if a%2==0 else ((3*a+1)//2,3*b//2)))
        if 2*b<=capslope: nb.append((2*a,2*b))
        if (2*a-1)%3==0 and (2*b)%3==0 and 2*a-1>0: nb.append(((2*a-1)//3,2*b//3))
        for y in nb:
            if y not in seen: seen.add(y); dq.append(y)
    return seen
def report(r,M,capR):
    A0=(91+288*r,288*M); G=(9*A0[0]-1,9*A0[1])
    NA=nbhd(A0,capR*A0[1]); NB=nbhd(G,capR*A0[1])
    out=[]
    for name,N,other in (('A',NA,NB),('B',NB,NA)):
        for (a,b) in N:
            row=bottom_row(a,b)
            if row and (a,b)!=A0:
                out.append((F(b,A0[1]),name,'c ',row,hclass(row,a,b)[1],a,b,(9*a-1,9*b) in other))
            if b%81==0 and a%81==8:
                c=((a+1)//9,b//9); row=bottom_row(*c)
                if row and c!=A0:
                    out.append((F(c[1],A0[1]),name,'9c-1',row,hclass(row,*c)[1],c[0],c[1],c in other))
    out.sort()
    return len(NA),len(NB),out
if __name__=='__main__':
    r,M,capR=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
    na,nb_,out=report(r,M,capR)
    print('class t=%d mod %d  |N_A|=%d |N_B|=%d  bottom contacts: %d'%(r,M,na,nb_,len(out)))
    for o in out[:int(sys.argv[4]) if len(sys.argv)>4 else 40]:
        print('  ratio %-12s side %s end %-4s row %d h=%s  c=%d+%d t  closes=%s'%(str(o[0]),o[1],o[2],o[3],o[4],o[5],o[6],o[7]))
    print('closing:',[o for o in out if o[7]][:10])
