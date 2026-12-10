# For each residual family (row 303 height a: grades a-1,a+1, B=(1+2^a n)/3; row 314 height a: grades a,a+4,
# B=(2+2^(a+4) n)/9), list rational-centre helper gates H(n)=(N+2^s 3^e n)/3^d that are bottom parents,
# strictly cheaper than B on a ternary subclass of the family, and test whether the source grades connect.
import sys,pickle
from math import gcd
T=int(sys.argv[1]); DMAX=int(sys.argv[2]); K=DMAX+2; M=3**K
pairs=pickle.load(open('pairs_T%d.pkl'%T,'rb'))
def Tm(x): return x//2 if x%2==0 else (3*x+1)//2
def bottom(H): return H%288==244 or H%144==91 or H%288==82
def verify(H,t1,t2,m1,m2):
    x=H
    for _ in range(t1): x=Tm(x)
    y=9*H-1
    for _ in range(t2): y=Tm(y)
    return x==m1 and y==m2
def fam(row,a):
    # returns (slope num, slope den, const num) of B = (c + num*n)/den, grades, class test
    if row==303: return (1,2**a,3,(a-1,a+1),lambda n:(1+2**a*n)%3==0 and ((1+2**a*n)//3)%144==91)
    if row==314: return (2,2**(a+4),9,(a,a+4),lambda n:(2+2**(a+4)*n)%9==0 and ((2+2**(a+4)*n)//9)%288==82)
def run(row,a,verbose=False):
    c,num,den,(ga,gb),member=fam(row,a)
    classes=[r for r in range(1,2*M,2) if r%3 and member(r+2*M*5)]   # odd n mod 2*3^K
    # family 2-adic condition: n odd only (checked: membership must not depend on n mod 2^k)
    edges=[]
    for (N,d,t1,o1,t2,o2) in pairs:
        if d>DMAX: continue
        for s in range(max(t1,t2),200):
            fl=[o1-d] if d>0 else range(max(0,o1,o1-o2-2)-o1+o1, o1+40)
            done=False
            for f1 in fl:
                e=f1-o1+d
                if e<0: continue
                f2=f1-o1+o2+2
                if f2<0: continue
                # slope 2^s 3^e/3^d  vs num/den
                if 2**s*3**e*den>num*3**d: done=(f1==fl[0]); break
                g1=s-t1+2*f1; g2=s-t2+2*f2
                # uniform 2-adic bottom test: all odd n mod 64 in guard class
                ok=[]
                for r in classes:
                    Hn=N+2**s*3**e*r
                    if Hn%3**d: continue
                    good=True
                    for q in range(32):
                        n=r+2*M*q  # varies n mod 64 over odd residues
                        Hq=(N+2**s*3**e*n)//3**d
                        B=(c+num*n)//den
                        if not(Hq>0 and bottom(Hq) and Hq<B): good=False;break
                    if good:
                        n=r+2*M*7; Hq=(N+2**s*3**e*n)//3**d
                        assert verify(Hq,t1,t2,1+2**(s-t1)*3**f1*n,1+2**(s-t2)*3**f2*n),(N,d,s,f1)
                        ok.append(r)
                if ok: edges.append((g1,g2,frozenset(ok),(N,d,s,f1,t1,o1,t2,o2)))
            if done: break
    # connectivity per class
    closed=[]
    for r in classes:
        par={}
        def find(x):
            par.setdefault(x,x)
            while par[x]!=x: par[x]=par[par[x]]; x=par[x]
            return x
        for g1,g2,ok,_ in edges:
            if r in ok and g1!=g2: par[find(g1)]=find(g2)
        if find(ga)==find(gb): closed.append(r)
    kinds=sorted(set((g1-ga,g2-ga) for g1,g2,ok,_ in edges if g1!=g2))
    print(row,a,'classes',len(classes),'edges',len(edges),'closed classes',len(closed),'edge offsets',kinds[:40])
    if verbose or closed:
        for g1,g2,ok,info in edges:
            if g1!=g2 and (not closed or set(closed)&ok): print('   ',g1-ga,g2-ga,len(ok),info)
    return closed,edges
if __name__=='__main__':
    row=int(sys.argv[3])
    for a in range(int(sys.argv[4]),int(sys.argv[5])+1): run(row,a,verbose=len(sys.argv)>6)
