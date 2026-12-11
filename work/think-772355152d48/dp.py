# Exact-integer DP bounds.  N(L) >= #{B in S^0, size L, paid route into 9B-1 by search(L+1) or bank};  M(L) <= |S^0_L|.
import sys
K=196609
Ls=sorted(set(list(range(40,201))+[250,300,400,500,750,1000,1500,2000,3000]))
Lmax=int(sys.argv[1]) if len(sys.argv)>1 else 1000
Ls=[L for L in Ls if L<=Lmax]
P3=[3**i for i in range(Lmax+8)]; P2=[2**i for i in range(Lmax+8)]
G_num,G_den=999*9*K,1000
need_m={L-16 for L in Ls}; need_M={L-2:L for L in Ls}
# c2 DP: words with 1001*3^a > 1000*2^i for 1<=i<=len ; A[j] = # of those with 1000*3^a >= 999*9K*2^j
row={0:1}; A=[0]*(Lmax+2); c2rows={}
for i in range(1,Lmax+2):
    new={}
    for a,c in row.items():
        for a2 in (a,a+1):
            if 1001*P3[a2]>1000*P2[i]: new[a2]=new.get(a2,0)+c
    row=new
    A[i]=sum(c for a,c in row.items() if G_den*P3[a]>=G_num*P2[i])
    if i in need_m: c2rows[i]=dict(row)
# c3 DP: W'[k] = # words length k with 9000*3^b >= 3996*2^i for 1<=i<=k
row={0:1}; Wp=[1]+[0]*(Lmax+2)
for i in range(1,Lmax+2):
    new={}
    for a,c in row.items():
        for a2 in (a,a+1):
            if 9000*P3[a2]>=3996*P2[i]: new[a2]=new.get(a2,0)+c
    row=new; Wp[i]=sum(row.values())
# M DP: words with prefix 111011, 3^a > 2^i all i; M(L)= # length L-2 with 3^a >= 2^(L+3)
pre=[1,1,1,0,1,1]; row={0:1}; M={}
for i in range(1,Lmax):
    new={}
    for a,c in row.items():
        opts=(a+pre[i-1],) if i<=6 else (a,a+1)
        for a2 in opts:
            if P3[a2]>P2[i]: new[a2]=new.get(a2,0)+c
    row=new
    if i in need_M:
        L=need_M[i]; M[L]=sum(c for a,c in row.items() if P3[a]>=P2[L+3])
from fractions import Fraction
import math
def lg(x): return math.log2(x) if x>0 else float('-inf')
out=[]
for L in Ls:
    m=L-16
    short=sum(A[j]*Wp[m-j] for j in range(1,m+1))
    longs=0
    for j in range(m+1,L+2):
        longs+=sum(c for a,c in c2rows[m].items() if G_den*P3[a+j-m]>=G_num*P2[j])
    N=short+longs+(m-1)
    r=Fraction(N,M[L]) if M[L] else None
    out.append((L,N,M[L]))
    if L%20==0 or L>200 or L<46:
        print(L,'log2N=%.2f log2M=%.2f  short/M=%.3e long/M=%.3e bank/M=%.3e  N/M=%.3e  log2M/L=%.4f'%(lg(N),lg(M[L]),short/M[L] if M[L] else -1,longs/M[L] if M[L] else -1,(m-1)/M[L] if M[L] else -1,float(r) if r is not None else -1, lg(M[L])/L))
worst=max((Fraction(N,Mv),L) for L,N,Mv in out if Mv and L>=60)
print('max N/M over computed L>=60: %.4e at L=%d'%(float(worst[0]),worst[1]))
import json; json.dump([(L,str(N),str(Mv)) for L,N,Mv in out],open('dp_table.json','w'))
