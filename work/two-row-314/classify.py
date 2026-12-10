import sys
CL={'213':(46,144),'224':(244,288),'235':(568,576),'303':(91,144),'313':(118,288),'314':(82,288),'325':(460,576),'214':(10,144),'225':(28,288)}
PR={'314':(3,1,4),'325':(3,2,5),'224':(2,2,4),'235':(2,3,5),'303':(3,0,3),'213':(2,1,3),'214':(2,1,4),'313':(3,1,3)}
def gates(tgt,k0,M,wu,wv):
    g,d,D=PR[tgt]; r,m=CL[tgt]; B0,Bs=r+m*k0,m*M
    u=(B0>>d,Bs>>d); v=((3**D*u[0]-1)>>g,(3**D*u[1])>>g); out=set()
    for (a,s),w in ((u,wu),(v,wv)):
        for L in w.strip('-'):
            if L=='H': a,s=a//2,s//2
            elif L=='O': a,s=(3*a+1)//2,3*s//2
            elif L=='D': a,s=2*a,2*s
            elif L=='I': a,s=(2*a-1)//3,2*s//3
            else:
                if L=='R': c,cs=(a+1)//9,s//9; n=(c,cs)
                else: c,cs=a,s; n=(9*a-1,9*s)
                nm=[x for x in CL if c%CL[x][1]==CL[x][0] and cs%CL[x][1]==0]
                out.add(nm[0] if nm else '?'); a,s=n
    return out
if __name__=='__main__':
    f=sys.argv[1]; bad=set(sys.argv[2].split(','))
    L=open(f).read().split('\n'); tgt=L[0].split()[2]
    nb=0;n=0;dens=0
    for l in L[2:]:
        if not l.strip(): continue
        k0,M,wu,wv=l.split(); n+=1
        if gates(tgt,int(k0),int(M),wu,wv)&bad: nb+=1; dens+=1/int(M)
    print(f,n,'cells',nb,'bad, density',dens)
