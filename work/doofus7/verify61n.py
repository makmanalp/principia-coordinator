import sys,json,random,math
random.seed(3)
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def orbit_aff(a,b,imax):
    out=[(a,b)]
    for i in range(imax):
        if b%2: break
        if a%2==0: a,b=a//2,b//2
        else: a,b=(3*a+1)//2,3*b//2
        out.append((a,b))
    return out
B0=-110
def forms(c0,n,s,k):
    hk=(-2*pow(3,-1,2**k))%2**k
    Ba,Bb=82+288*hk,288*2**k
    assert s<=0
    if n>=0: ca=c0+2**n*3**(-s)*(Ba-B0); cb=2**n*3**(-s)*Bb
    else:
        assert (Ba-B0)%2**(-n)==0 and Bb%2**(-n)==0
        ca=c0+3**(-s)*((Ba-B0)//2**(-n)); cb=3**(-s)*(Bb//2**(-n))
    return hk,(Ba,Bb),(ca,cb)
def cell(c0,n,s,k):
    hk,(Ba,Bb),(ca,cb)=forms(c0,n,s,k)
    res=[]
    for (xa,xb),(ya,yb) in (((Ba,Bb),(ca,cb)),((9*Ba-1,9*Bb),(9*ca-1,9*cb))):
        ox=orbit_aff(xa,xb,3000); oy=orbit_aff(ya,yb,3000)
        m=None
        for i in range(len(ox)):
            j=i+n
            if 0<=j<len(oy) and ox[i]==oy[j]: m=(i,j,ox[i]); break
        if m is None: return None
        res.append(m)
    return dict(k=k,hk=hk,B=(Ba,Bb),c=(ca,cb),arm1=res[0],arm2=res[1])
def live(h): return (46+162*h)%64!=0 and (56+216*h)%128!=0 and (27*h-1)%2**17!=0
def raised(b): return b%2304==1522 or b%4608==370 or b%9216==2674 or b%9437184==6010930
def replay(c0,n,s,k,i1,j1,i2,j2,S,C,cnt):
    bad=0; lam=2**n*3**(-s)
    for _ in range(cnt):
        hk=(-2*pow(3,-1,2**k))%2**k
        h=hk+2**k*random.randrange(0,2**random.choice([6,40,300]))
        B=82+288*h; c=c0+lam*(B-B0)
        x,y=B,c
        for _ in range(i1): x=T(x)
        for _ in range(j1): y=T(y)
        ok=x==y
        x,y=9*B-1,9*c-1
        for _ in range(i2): x=T(x)
        for _ in range(j2): y=T(y)
        hc=(c-82)//288
        bad+= not(ok and x==y and c>0 and c%2304==2098 and c%9==1 and not raised(c) and live(hc) and c%S==C and c<2**30*B and h%2==0 and (3*h+2)%2**k==0)
    return bad
if __name__=="__main__":
 for x in json.load(open('cells61_-110.json')):
     lr,c0,n,s,free,kind,S,C,b3,a2=x
     kk=None
     for k in range(3,300):
         r=cell(c0,n,s,k)
         if r: kk=k; break
     print('cand c0',c0,(n,s),'ratio 2^%.2f'%lr,'gate',kind,'%d mod 2^%d 3^%d'%(C,a2,b3),'min k',kk,flush=True)
     if not kk: continue
     i1,j1,_=r['arm1']; i2,j2,_=r['arm2']
     lam=2**n*3**(-s)
     print('   lambda',lam,'c = %d*B + %d'%(lam,c0-lam*B0),'clocks arm1 T^%d B=T^%d c, arm2 T^%d(9B-1)=T^%d(9c-1)'%(i1,j1,i2,j2))
     print('   replay k=%d failures'%kk,replay(c0,n,s,kk,i1,j1,i2,j2,S,C,3000),'/3000; k+1..k+3',[replay(c0,n,s,kk+d,i1,j1,i2,j2,S,C,1000) for d in (1,2,3)],'; k-1:',replay(c0,n,s,kk-1,i1,j1,i2,j2,S,C,3000),'/3000')
     if kk<=51:
         r51=cell(c0,n,s,51); i1,j1,_=r51['arm1']; i2,j2,_=r51['arm2']
         print('   AT k=51: hk',r51['hk'],'B',r51['B'],'c',r51['c'],'clocks',(i1,j1),(i2,j2),'replay',replay(c0,n,s,51,i1,j1,i2,j2,S,C,3000))
         hc=(r51['c'][0]-82)//288; print('   h_c const mod 2^17',hc%131072,'h_c slope 2-adic val',( (r51['c'][1]//288)&-(r51['c'][1]//288)).bit_length()-1)
