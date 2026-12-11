"""Part question (1): list the minimal one-paid balls for level e up to word length L: prefix p, backward word, centre, radius,
and the forward count (k forced steps, q odd among them). usage: table.py e L"""
import sys
e=int(sys.argv[1]); LMAX=int(sys.argv[2]); P3=[3**k for k in range(80)]
info={}
def add(D,r,rec):
    if (D,r) not in info: info[(D,r)]=rec
def valid(i,C,J,p):
    K=i+3; mod=1<<K
    y=(-(2**(i+1)+C)*pow(P3[J],-1,mod))%mod; q=0
    for k in range(0,i+4-p):
        if k>0:
            if y&1: q+=1; y=(3*y+1)>>1
            else: y>>=1
        ex=i+1-p-k
        if (ex>=0 and (P3[q+p]<<ex) < P3[J]) or (ex<0 and P3[q+p] < (P3[J]<<(-ex))): return (k,q)
    return None
level=[(0,0,0,'')]
for L in range(LMAX+1):
    for (i,j,c,w) in level:
        C=2*c+P3[j]; J=j+e+1
        if j>0 and (1<<i)<P3[j]: add(j,(c*pow(1<<i,-1,P3[j]))%P3[j],('free',0,w,i,j,0,0))
        r=valid(i,C,J,0)
        if r: add(J,(C*pow(1<<(i+1),-1,P3[J]))%P3[J],('paid',0,w,i,j)+r)
        if i>=1:
            if j>=2 and 9*(1<<i)<4*P3[j]:
                t=(4*c*pow(1<<i,-1,P3[j])-5)%P3[j]
                if t%9==0: add(j-2,(t//9)%P3[j-2],('free',2,w,i,j,0,0))
            t=(C*pow(1<<(i-1),-1,P3[J])-5)%P3[J]
            r=valid(i,C,J,2)
            if t%9==0 and r: add(J-2,(t//9)%P3[J-2],('paid',2,w,i,j)+r)
    level=[x for (i,j,c,w) in level for x in ((i+1,j,2*c,w+'a'),(i+1,j+1,2*c+P3[j],w+'b'))]
keys=sorted(info); kept=[]
ks=set()
for (D,r) in keys:
    if any((D2,r%P3[D2]) in ks for D2 in range(0,D)): continue
    ks.add((D,r)); kept.append((D,r))
cov=sum(3.0**-D for D,r in kept)
print('level e=%d, words up to length %d: %d minimal balls, uncovered share %.6f'%(e,LMAX,len(kept),1-cov))
print('n mod 3^D | type | prefix B^p | backward word (from n, or from T^2 n if p=2) | i | j | forward k | odd q')
for (D,r) in kept:
    t,p,w,i,j,k,q=info[(D,r)]
    print('%d mod 3^%d | %s | %d | %s | %d | %d | %d | %d'%(r,D,t,p,w or '-',i,j,k,q))
