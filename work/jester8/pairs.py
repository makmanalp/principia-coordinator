import pickle,sys
gates=pickle.load(open('gates.pkl','rb'))
def v(n,p):
    k=0
    while n%p==0: n//=p;k+=1
    return k
G=[(c,v(s,2),v(s,3)) for c,s in gates]
def classes(Bs):
    cl=sorted({(c%3**b,b) for c,a,b in G if (Bs-c)%(2**a)==0},key=lambda x:x[1])
    keep=[]
    for r,b in cl:
        if not any(r%3**b2==r2 for r2,b2 in keep): keep.append((r,b))
    return keep
def run(hs,J):
    Bs=82+288*hs; cl=classes(Bs)
    M=max(b for r,b in cl)
    out=[]
    for r,b in cl:
        # caller: B = r mod 3^b ; x=B-Bs known mod 3^b only -> helper known mod 3^b (i=0) ; for compat with class (r2,b2) need b2<=b else partial (sub-share)
        x=(r-Bs)%3**b
        for j in range(1,J+1):
            i=0
            while 3**i<2**j:
                cmod=(Bs+x*3**i*pow(2,-j,3**b))%3**b   # helper mod 3^b (valid mod 3^(b) since mult by 3^i only helps)
                for r2,b2 in cl:
                    m=min(b,b2)
                    if (cmod-r2)%3**m==0:
                        out.append((hs,(r,b),(j,i),(r2,b2),'full' if b2<=b else 'sub 3^-%d'%(b2-b)))
                i+=1
    return cl,out
for hs in map(int,sys.argv[2:]):
    cl,out=run(hs,int(sys.argv[1]))
    print('h*',hs,'classes',len(cl),'b-hist',sorted({b:sum(1 for _,x in cl if x==b) for _,b in cl}.items()),'pairs',len(out))
    for o in [o for o in out if o[4]=="full"][:12]: print('   ',o)
