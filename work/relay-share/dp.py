#!/usr/bin/env python3
"""Exact ballot DP.  W(L): words of length L, prefix 111011, 3^{o_j} > 2^j for 1<=j<=L  (proxy: Z_L ~ W(L)/18).
D_R(m): words of length m, prefix 111011, 2^j <= 3^{o_j} (j<=m), 2^{m+R} <= 3^{o_m}   (RegistryRowZeroWordCount.Denominator with 5 -> R).
Prints D_R(L-R)*2^R/W(L) = share of live mass certified by reserve R (if Z=W/18), for several R."""
import sys
from math import log
LMAX=int(sys.argv[1]); Rs=[5,8,12,16,17,19,20,22,24]
PRE=[1,1,1,0,1,1]
mo=[0]*(LMAX+40)  # least o with 3^o >= 2^j
o=0
for j in range(LMAX+40):
    while 3**o < 2**j: o+=1
    mo[j]=o
def run(strict,L):
    # returns list rows[j] = dict o->count for j=6..L
    cur={sum(PRE):1}; rows={6:cur}
    for j in range(7,L+1):
        nx={}
        need=mo[j]  # 3^o >= 2^j (never equal for j>=1)
        for oo,c in cur.items():
            for b in (0,1):
                o2=oo+b
                if o2>=need: nx[o2]=nx.get(o2,0)+c
        cur=nx; rows[j]=cur
    return rows
rows=run(True,LMAX)
W={j:sum(r.values()) for j,r in rows.items()}
def D(R,m):
    if m<6: return 0
    need=mo[m+R]
    return sum(c for oo,c in rows[m].items() if oo>=need)
if __name__=="__main__":
    for L in [36,40,64,100,128,200,256,400,600,1000,1500,2000,3000]:
        if L>LMAX: break
        print(L,"log2W/L %.4f"%(log(W[L],2)/L)," ".join("R%d:%.3e"%(R,D(R,L-R)*2**R/W[L]) for R in Rs))
