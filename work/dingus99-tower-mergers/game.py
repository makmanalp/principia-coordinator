import sys; sys.path.insert(0,"."); from fam import T, wclass
def beta(W):
    b=0
    for p,c in enumerate(W):
        if c=='1': b=3*b+2**p
    return b
def ending(z):
    """move-A game: returns (RP,RQ) equal length, equal number of odd letters, beta(RQ)-beta(RP)=3^i z"""
    assert z>=1
    P=[];Q=[]
    while z:
        p=(z&-z).bit_length()-1
        y=3*z+(1<<p)
        q=(y&-y).bit_length()-1
        z=y-(1<<q); P.append(p); Q.append(q)
    l=Q[-1]+1
    RP=['0']*l; RQ=['0']*l
    for p in P: RP[p]='1'
    for q in Q: RQ[q]='1'
    return ''.join(RP),''.join(RQ)
def cell_merger(s,e):
    M=(1+e)*3**s+1; r=s; v=[]
    while r>0:
        if M%2==0: M//=2; v.append('0')
        else: M=(M+3**(r-1))//2; r-=1; v.append('1')
    RP,RQ=ending(M)
    return ''.join(v)+RP, '0'*len(v)+RQ, M, len(v)
def inE(n):
    x=n
    for _ in range(n.bit_length()):
        x=T(x)
        if x<n: return False
    return True
if __name__=="__main__":
    # 1. game check
    ZM=int(sys.argv[1]); S=int(sys.argv[2]); mi=0; ml=0
    for z in range(1,ZM+1):
        RP,RQ=ending(z); i=RP.count('1')
        assert RQ.count('1')==i and len(RP)==len(RQ) and beta(RQ)-beta(RP)==3**i*z
        mi=max(mi,i); ml=max(ml,len(RP)-z.bit_length())
    print("game ok for z<=",ZM,"max odd letters",mi,"max (length - bitlength z)",ml)
    # 2. cells
    fails=0; tot=0; inS=0; rows=[]
    for e in (0,1):
        for s in range(5,S+1):
            n=s-5; h=3+2*n+e
            V,Vp,N,t=cell_merger(s,e); j=len(V); i=V.count('1'); ip=Vp.count('1')
            assert i==ip+s
            # merger equation of n-8ed59b3f00 Thm 1
            assert beta(Vp)-beta(V)==(1+e)*3**i+3**ip
            assert V[0]==('0' if e==0 else '1')
            w0=wclass(n,e,V); m2=2**j
            wres3=(17*pow(2**h,-1,243))%243
            w=(w0+m2*(((wres3-w0)*pow(m2,-1,243))%243))
            for rep in range(3):
                ww=w+rep*m2*243; assert ww%2==1
                tt=2**h*ww; k=(tt-17)//243; assert 243*k+17==tt
                B=10+144*k; a=B; b=9*B-1; c=7+2*n+e+j
                for _ in range(c): a=T(a); b=T(b)
                tot+=1
                if a!=b: fails+=1
                if rep==0 and inE(4*B-1): inS+=1
            rows.append((h,n,e,j,N,t,w0))
    print("cells s=5..%d both e: %d members replayed, %d failures; least members with source 4B-1 in E: %d of %d"%(S,tot,fails,inS,len(rows)))
    rows.sort()
    for r in rows[:14]: print("h=%d n=%d e=%d j=%d exitN=%d exit_t=%d w=%d mod 2^%d"%(r[0],r[1],r[2],r[3],r[4],r[5],r[6],r[3]))
    import statistics
    print("max exit N:",max(r[4] for r in rows),"j/h at largest h:",[(r[0],r[3]) for r in rows[-4:]], "max j-2s:",max(r[3]-2*(r[1]+5) for r in rows),"min j-2s",min(r[3]-2*(r[1]+5) for r in rows))
