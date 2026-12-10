# Rational-centre gates for residual families; see gates.py header.  Exact integers only.
import sys,pickle
T=int(sys.argv[1]); DMAX=int(sys.argv[2])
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
    if row==303: return (1,2**a,3,(a-1,a+1),lambda n:(1+2**a*n)%3==0 and ((1+2**a*n)//3)%144==91)
    if row==314: return (2,2**(a+4),9,(a,a+4),lambda n:(2+2**(a+4)*n)%9==0 and ((2+2**(a+4)*n)//9)%288==82)
def crt_odd(r,m):  # odd representative of r mod m (m odd)
    return r if r%2 else r+m
def compatible(c1,c2):
    (k1,r1),(k2,r2)=c1,c2
    if k1>k2: (k1,r1),(k2,r2)=(k2,r2),(k1,r1)
    return (k2,r2) if r2%3**k1==r1 else None
def run(row,a,verbose=False):
    c,num,den,(ga,gb),member=fam(row,a)
    edges=[]
    for (N,d,t1,o1,t2,o2) in pairs:
        if d>DMAX: continue
        s=max(t1,t2)
        while True:
            if d>0:
                if 2**s*den>=num*3**d and not (2**s*den==num*3**d): break
                f1=o1-d; f2=o2+2-d
                if f2>=0 and f1>=0:
                    m=3**d; r0=(-N*pow(2**s,-1,m))%m
                    k=max(d+2,3); mk=3**k
                    for r in range(r0,mk,m):
                        n0=crt_odd(r,mk)
                        if not member(n0+2*mk*64): continue
                        good=True
                        for q in range(32):
                            n=n0+2*mk*q
                            H=(N+2**s*n)//m; B=(c+num*n)//den
                            if not (H>0 and H<B and bottom(H)): good=False;break
                        if good:
                            n=n0+2*mk*9; H=(N+2**s*n)//m
                            g1=s-t1+2*f1; g2=s-t2+2*f2
                            assert verify(H,t1,t2,1+2**(s-t1)*3**f1*n,1+2**(s-t2)*3**f2*n),(N,d,s)
                            if g1!=g2: edges.append((g1,g2,(k,r),(N,d,s,t1,o1,t2,o2)))
            else:
                if 2**s*den>num: break
                for e in range(0,60):
                    if 2**s*3**e*den>num: break
                    f1=o1+e; f2=o2+2+e
                    for r in range(27):
                        if r%3==0: continue
                        n0=crt_odd(r,27)
                        if not member(n0+54*64): continue
                        good=True
                        for q in range(32):
                            n=n0+54*q
                            H=N+2**s*3**e*n; B=(c+num*n)//den
                            if not (H>0 and H<B and bottom(H)): good=False;break
                        if good:
                            n=n0+54*9; H=N+2**s*3**e*n
                            g1=s-t1+2*f1; g2=s-t2+2*f2
                            assert verify(H,t1,t2,1+2**(s-t1)*3**f1*n,1+2**(s-t2)*3**f2*n),(N,d,s)
                            if g1!=g2: edges.append((g1,g2,(3,r),(N,d,s,t1,o1,t2,o2)))
            s+=1
    # path search ga -> gb with compatible ternary guards
    best=None
    seen={}
    stack=[(ga,None,[])]
    found=[]
    while stack:
        g,con,path=stack.pop()
        if g==gb: found.append((con,path)); continue
        if len(path)>=6: continue
        for ed in edges:
            for (u,v) in ((ed[0],ed[1]),(ed[1],ed[0])):
                if u!=g: continue
                nc=ed[2] if con is None else compatible(con,ed[2])
                if nc is None: continue
                key=(v,nc)
                if key in seen and seen[key]<=len(path)+1: continue
                seen[key]=len(path)+1
                stack.append((v,nc,path+[ed]))
    offs=sorted(set((e[0]-ga,e[1]-ga) for e in edges))
    print(row,a,'edges',len(edges),'offsets',offs[:30],'closing paths',len(found),flush=True)
    for con,path in found[:5]:
        print('   CLOSE on n mod 3^%d = %d: '%con,[(p[0]-ga,p[1]-ga,p[3]) for p in path])
    if verbose:
        for e in edges: print('   ',e[0]-ga,e[1]-ga,e[2],e[3])
if __name__=='__main__':
    row=int(sys.argv[3])
    for a in range(int(sys.argv[4]),int(sys.argv[5])+1): run(row,a,verbose=len(sys.argv)>6)
