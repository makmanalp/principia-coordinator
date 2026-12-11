import sys,json,random
random.seed(7)
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def v2(n):
    e=0
    while n%2==0: n//=2; e+=1
    return e
def orbit_aff(a,b,imax):
    """affine forms of T^i(a+b z) for all z>=0, valid while 2 | slope decides parity: returns list of (a_i,b_i)"""
    out=[(a,b)]
    for i in range(imax):
        if b%2: break          # parity depends on z: stop (rigorous affine range)
        if a%2==0: a,b=a//2,b//2
        else: a,b=(3*a+1)//2,3*b//2
        out.append((a,b))
    return out
def cell(h0,hp,n,s,k):
    hk=h0%2**k
    # h=hk+2^k z ; h_c = hp + 2^n 3^-s (h-h0)
    num=(hk-h0)*3**(-s); 
    if n<0 and (num%2**(-n) or k+n<0): return None
    hc_a=hp+(num*2**n if n>=0 else num//2**(-n)); hc_b=2**(k+n)*3**(-s)
    Ba,Bb=82+288*hk,288*2**k; ca,cb=82+288*hc_a,288*hc_b
    res=[]
    for (xa,xb),(ya,yb) in (((Ba,Bb),(ca,cb)),((9*Ba-1,9*Bb),(9*ca-1,9*cb))):
        ox=orbit_aff(xa,xb,2000); oy=orbit_aff(ya,yb,2000)
        m=None
        for i in range(len(ox)):
            j=i+n
            if 0<=j<len(oy) and ox[i]==oy[j]: m=(i,j,ox[i]); break
        if m is None: return None
        res.append(m)
    return dict(k=k,hk=hk,B=(Ba,Bb),hc=(hc_a,hc_b),c=(ca,cb),arm1=res[0],arm2=res[1])
def replay(h0,hp,n,s,k,i1,j1,i2,j2,cnt):
    bad=0
    for _ in range(cnt):
        h=h0%2**k+2**k*random.randrange(0,2**random.choice([6,40,300]))
        d=(h-h0)*3**(-s)
        if n<0 and d%2**(-n): bad+=1; continue
        hc=hp+(d*2**n if n>=0 else d//2**(-n)); B=82+288*h; c=82+288*hc
        x,y=B,c
        for _ in range(i1): x=T(x)
        for _ in range(j1): y=T(y)
        ok=x==y
        x,y=9*B-1,9*c-1
        for _ in range(i2): x=T(x)
        for _ in range(j2): y=T(y)
        bad+= not(ok and x==y and c>0 and hc%8==7)
    return bad
h0=int(sys.argv[1]); cap=65 if h0%2 else 30; top=int(sys.argv[2])
best=None
for x in json.load(open('cells_%d.json'%h0))[:top]:
    lr,hp,n,s,free,kind,S,C,b3,a2=x
    kk=None
    for k in range(max(3,-n),400):
        r=cell(h0,hp,n,s,k)
        if r: kk=k; break
    print('cand hp',hp,(n,s),'ratio 2^%.2f'%lr,'gate',kind,'S=2^%d 3^%d'%(a2,b3),'min k',kk,flush=True)
    if kk and (best is None or kk<best[0]): best=(kk,x,r)
kk,x,r=best; lr,hp,n,s,free,kind,S,C,b3,a2=x
print('BEST',x); print(json.dumps(r,default=str))
c0=82+288*hp
# gate congruence on the cylinder: c-c0 divisible by 2^(5+n+k) 3^(2-s)
print('gate: c0 mod S == C',c0%S==C,' 2-part ok',5+n+kk>=a2,' 3-part ok',2-s>=b3,' c=c0 mod 2^%d 3^%d'%(5+n+kk,2-s))
print('helper comp5',hp%8==7,'not special',hp%32768!=20871,'cylinder fixes h_c mod 2^%d'%(n+kk), 'need >=15:',n+kk>=15)
Ba,Bb=r['B']; ca,cb=r['c']
print('inequality c<2^%d B: const'%cap,ca<2**cap*Ba,'slope',cb<=2**cap*Bb,'slope ratio 2^%.3f'%(__import__('math').log2(cb/Bb)))
i1,j1,_=r['arm1']; i2,j2,_=r['arm2']
print('replay k=%d: failures'%kk,replay(h0,hp,n,s,kk,i1,j1,i2,j2,6000),'/6000 ; k+1..k+4:',[replay(h0,hp,n,s,kk+d,i1,j1,i2,j2,2000) for d in (1,2,3,4)],'; k-1:',replay(h0,hp,n,s,kk-1,i1,j1,i2,j2,6000),'/6000')
