# Exact density of the union of source classes of the paper request rays, and comparison
# with classical sieves (2^k stopping-time, 3^k preimage, affine merge) at the same modulus.
# Pure Python, exact integers.
import sys,collections
from fractions import Fraction
sys.path.insert(0,'<repo>/work/think-bd366b6c45d1')
from nat import rays,T
def v(n,p):
    k=0
    while n%p==0: n//=p;k+=1
    return k
def setcls(a,r,m):
    a[r::m]=b'\x01'*len(range(r,len(a),m))
M0=2**11*3**5
classes=sorted(set((sb%ss,ss) for sb,ss,_,_ in rays))
for r,ss in classes: assert M0%ss==0 or ss%M0==0
def words(J):
    out=[(0,0,0)]; cur=[(0,0,0)]
    for _ in range(J):
        nxt=[]
        for j,o,c in cur:
            nxt.append((j+1,o,2*c)); nxt.append((j+1,o+1,2*c+3**o))
        out+=nxt; cur=nxt
    return out
def surv2(k):
    s=bytearray(2**k)
    for r in range(2**k):
        x=r; o=0; ok=1
        for j in range(1,k+1):
            if x&1: x=(3*x+1)>>1; o+=1
            else: x>>=1
            if 3**o<2**j: ok=0;break
        s[r]=ok
    return s
def kill3(k,J):
    s=bytearray(3**k)
    for j,o,c in words(J):
        if 0<o<=k and 2**j<3**o:
            setcls(s,(c*pow(2**j,-1,3**o))%3**o,3**o)
    return s
_W={}
def merge_row(r,A,B,J):
    """kill vector over n mod 3^B for n = r mod 2^A: exists i<=A, backward word (j<=J) with
    y=(2^j T^i(n)-c)/3^o integral and y<n for all large n."""
    if J not in _W: _W[J]=words(J)
    M3=3**B; kill=bytearray(M3); x=r;p=0;d=0
    for i in range(0,A+1):
        if i>0:
            if x&1: x=(3*x+1)>>1; d=3*d+2**(i-1); p+=1
            else: x>>=1
        P3=3**p;I2=2**i
        for j,o,c in _W[J]:
            if o-p<=B and P3<<j < I2*3**o:
                rhs=I2*c-(d<<j)
                if o<=p:
                    if rhs%3**o==0: return bytearray(b'\x01'*M3)
                elif rhs%P3==0:
                    e=o-p; setcls(kill,(rhs//P3*pow(2**j,-1,3**e))%3**e,3**e)
    return kill
if __name__=='__main__':
    print('rays',len(rays),'source classes',len(classes))
    # ---- exact density
    coarse=bytearray(M0); fine=collections.defaultdict(list)
    for r,ss in classes:
        if M0%ss==0: setcls(coarse,r,ss)
        else: fine[r%M0].append((r,ss))
    f={}  # rho -> Fraction of the cell covered by sources
    for rho in range(M0):
        if coarse[rho]: f[rho]=Fraction(1)
    nfinecells=0
    for rho,cl in fine.items():
        if coarse[rho]: continue
        nfinecells+=1
        Lr=1
        for r,ss in cl:
            while Lr%ss: Lr*= 2 if v(ss,2)>v(Lr,2) else 3
        n=Lr//M0; a=bytearray(n)
        for r,ss in cl:
            # x=rho+M0*u = r mod ss  <=> u = (r-rho)/M0 mod ss/M0
            setcls(a,((r-rho)//M0)%(ss//M0),ss//M0)
        f[rho]=Fraction(sum(a),n)
    dens=sum(f.values())/M0
    print('cells mod 2^11*3^5 fully source:',sum(coarse),' partially:',nfinecells)
    print('EXACT source density =',dens,'= %.8f'%float(dens),' (denominator 2^%d*3^%d)'%(v(dens.denominator,2),v(dens.denominator,3)))
    for q in (4,3,8,16,32,9,27):
        print(' cells meeting sources mod',q,':',sorted(set(rho%q for rho in f)))
    # ---- classical sieves at the same modulus
    for k in (4,8,11,12,16,17):
        s2=surv2(k); print('2^%d stopping sieve survivors %d/%d = %.6f'%(k,sum(s2),2**k,sum(s2)/2**k))
    for k in (1,2,3,4,5,6,8,10):
        k3=kill3(k,int(k*1.585)+1); print('3^%d preimage sieve survivors %d/%d = %.6f'%(k,3**k-sum(k3),3**k,1-sum(k3)/3**k))
    s2=surv2(11); k3=kill3(5,8)
    def cmp(name,G):
        g=sum(G)
        print(name,': survivors %d/%d = %.6f'%(g,M0,g/M0))
        print('   density src&G = %.6f, src minus G = %.6f, G cells with no source = %d (%.6f), G cells fully source %d'%(
          float(sum(f[x] for x in f if G[x])/M0), float(sum(f[x] for x in f if not G[x])/M0),
          sum(1 for x in range(M0) if G[x] and x not in f), sum(1 for x in range(M0) if G[x] and x not in f)/M0,
          sum(1 for x in f if G[x] and f[x]==1)))
    C=bytearray(1 if (s2[x%2048] and not k3[x%243]) else 0 for x in range(M0))
    cmp('classical product (2^11 stopping x 3^5 preimage)',C)
    for J in (0,4,8,11):
        rows=[merge_row(r,11,5,J) for r in range(2048)]
        G=bytearray(0 if rows[x%2048][x%243] else 1 for x in range(M0))
        cmp('affine merge sieve at 2^11*3^5, backward depth J=%d'%J,G)
        open('merge%d.bin'%J,'wb').write(G)
    # ---- per class at its own modulus
    cnt=collections.Counter(); S2={a:surv2(a) for a in range(6,18)}; K3={b:kill3(b,int(b*1.585)+1) for b in range(2,11)}
    for r,ss in classes:
        a=v(ss,2);b=v(ss,3)
        k2=not S2[a][r%2**a]; k3_=bool(K3[b][r%3**b]); km=bool(merge_row(r%2**a,a,b,8)[r%3**b])
        cnt[(k2,k3_,km)]+=1
    print('per source class at own modulus (killed by 2^a stopping, 3^b preimage, merge J=8):',sorted(cnt.items()))
