# All L in [40,Lmax]: exact N(L), M(L) (same definitions as dp.py), single pass.
import sys,math,json
from fractions import Fraction
K=196609; Lmax=int(sys.argv[1])
P3=[3**i for i in range(Lmax+8)]; P2=[2**i for i in range(Lmax+8)]
Gn,Gd=999*9*K,1000
row={0:1}; Wp=[1]+[0]*(Lmax+2)
for i in range(1,Lmax+2):
    new={}
    for a,c in row.items():
        for a2 in (a,a+1):
            if 9000*P3[a2]>=3996*P2[i]: new[a2]=new.get(a2,0)+c
    row=new; Wp[i]=sum(row.values())
pre=[1,1,1,0,1,1]; row={0:1}; M={}
for i in range(1,Lmax):
    new={}
    for a,c in row.items():
        for a2 in ((a+pre[i-1],) if i<=6 else (a,a+1)):
            if P3[a2]>P2[i]: new[a2]=new.get(a2,0)+c
    row=new; L=i+2
    if L>=40: M[L]=sum(c for a,c in row.items() if P3[a]>=P2[L+3])
row={0:1}; A=[0]*(Lmax+2); tab=[]
for i in range(1,Lmax-15):
    new={}
    for a,c in row.items():
        for a2 in (a,a+1):
            if 1001*P3[a2]>1000*P2[i]: new[a2]=new.get(a2,0)+c
    row=new; A[i]=sum(c for a,c in row.items() if Gd*P3[a]>=Gn*P2[i])
    m=i; L=m+16
    if L>=40:
        short=sum(A[j]*Wp[m-j] for j in range(1,m+1))
        longs=sum(sum(c for a,c in row.items() if Gd*P3[a+j-m]>=Gn*P2[j]) for j in range(m+1,L+2))
        tab.append((L,short+longs+m,M[L],short,longs))
mx=max((Fraction(N,Mv),L) for L,N,Mv,_,_ in tab)
print('L range',tab[0][0],tab[-1][0],'max N/M = %.5e at L=%d'%(float(mx[0]),mx[1]))
for lo,hi in ((40,100),(100,300),(300,1000),(1000,2000),(2000,3000),(3000,5000)):
    s=[(Fraction(N,Mv),L) for L,N,Mv,_,_ in tab if lo<=L<hi]
    if s:
        a=max(s); b=min(s)
        sh=max(Fraction(x[3],x[2]) for x in tab if lo<=x[0]<hi); lg=max(Fraction(x[4],x[2]) for x in tab if lo<=x[0]<hi)
        print('L in [%d,%d): max N/M %.4e (L=%d) min %.4e (L=%d); max short/M %.3e max long/M %.3e'%(lo,hi,float(a[0]),a[1],float(b[0]),b[1],float(sh),float(lg)))
for L,N,Mv,_,_ in tab:
    if L in (40,64,100,200,500,1000,2000,3000,Lmax): print(L,'log2 N = %.3f  log2 M = %.3f  N/M=%.4e'%(math.log2(N),math.log2(Mv),N/Mv))
json.dump([(L,str(N),str(Mv)) for L,N,Mv,_,_ in tab],open('dp_table_all.json','w'))
