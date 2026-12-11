#!/usr/bin/env python3
"""Exact block bound.  Words: length Lam, prefix 111011, 3^{o_j} >= 2^j for j <= Lam (ballot).  n(w) in [0,2^Lam).
Block of reserve R: prefix p of length m = Lam-R that is ballot and FIRST reaches 3^{o_m} >= 2^Lam at m; all 2^R
extensions are ballot, n = n0 + 2^m u.  K(R) = N_{m-1}(O-1), O = mo[Lam].  W(Lam) = sum_R K(R) 2^R (checked).
Row-zero band members of a block (u >= 2^(R-1), n = 3 mod 9): between floor and ceil of 2^(R-1)/9, >= G(R) of them in C.
Prints, per Lam:  lower bound for #(Z cap C)/#Z  and for min-class share c (per class a mod 3^8: floor(2^(R-1)/3^10))."""
import sys
LMAX=int(sys.argv[1]) if __name__=="__main__" else 400; HS=140
G={}
for line in open("gmin.txt"):
    t=line.split(); G[int(t[0])]=int(t[1])
GS={}
try:
    for line in open("gstep.txt"):
        t=line.split(); GS[(int(t[0]),int(t[1]))]=int(t[2])
except FileNotFoundError: pass
STEP=('--uniform' not in sys.argv)
def Gf(R,m=None):
    # guaranteed covered row-zero members of a block of reserve R with prefix length m (step 2^(m-6) in a)
    if R<4: return 0
    if STEP and m is not None and (R,(m-6)%4374) in GS: return GS[(R,(m-6)%4374)]
    if R in G: return G[R]
    return (2**(R-1)//9//6561)*4825
mo=[0]*(LMAX+2); o=0
for j in range(LMAX+2):
    while 3**o < 2**j: o+=1
    mo[j]=o
# rows[j] = list over h=0..HS-1 of N_j(mo[j]+h) ; exact totals W[j] ; full dict DP
cur={5:1}; rows={}; W={}
for j in range(7,LMAX+1):
    nx={}; need=mo[j]
    for oo,c in cur.items():
        if oo>=need: nx[oo]=nx.get(oo,0)+c
        nx[oo+1]=nx.get(oo+1,0)+c
    cur=nx; W[j]=sum(cur.values()); rows[j]={oo:c for oo,c in cur.items() if oo<need+HS}
def report(Lam):
    O=mo[Lam]; num=0; den=0; wsum=0; cls=0; mass=[0]*8
    for R in range(0,Lam-8):
        m=Lam-R; c=rows[m-1].get(O-1,0) if O-1>=mo[m-1] else 0
        if O-1-mo[m-1]>=HS: break
        if c==0: continue
        ub=1 if R==0 else -(-2**(R-1)//9)
        num+=c*Gf(R,m); den+=c*ub; wsum+=c*2**R; cls+=c*(2**(R-1)//59049 if R>0 else 0)
        for i,r0 in enumerate((9,10,11,12,13,15,17,20)):
            if R>=r0: mass[i]+=c*2**R
    tail=W[Lam]-wsum; assert tail>=0
    # |Z_Lam| <= sum_{R>=4} K(R) ceil(2^(R-1)/9) + #(ballot prefixes of length Lam-4 outside the R>=4 blocks)
    den4=0; in4=0
    for R in range(4,Lam-8):
        m=Lam-R
        if O-1<mo[m-1] or O-1-mo[m-1]>=HS: break
        c=rows[m-1].get(O-1,0); den4+=c*(-(-2**(R-1)//9)); in4+=c*2**(R-4)
    den_full=den4+(W[Lam-4]-in4)+(tail>>4)+1
    return num/den_full, cls*6561/den_full, tail/W[Lam], [x/W[Lam] for x in mass], den_full
if __name__=="__main__":
    for Lam in [24,28,32,36,40,50,64,100,128,200,256,400,600,1000,1500,2000,2500,3000]:
        if Lam>LMAX: break
        u,c,t,ms,_=report(Lam)
        print("Lam %4d  u>=%.4f  c>=%.5f  (untracked tail %.1e)  mass R>=9,10,11,12,13,15,17,20: "%(Lam,u,c,t)+" ".join("%.3f"%x for x in ms))
    for a,b in [(40,99),(100,199),(200,499),(500,999),(1000,1999),(2000,3003),(3004,4999),(5000,7999),(8000,LMAX)]:
        if b>LMAX: b=LMAX
        if a>b: break
        us=[(report(L)[0],L) for L in range(a,b+1)]; cs=[(report(L)[1],L) for L in range(a,b+1)]
        print("Lam %d..%d: min u %.4f (at %d) max u %.4f | min c %.5f (at %d)"%(a,b,min(us)[0],min(us)[1],max(us)[0],min(cs)[0],min(cs)[1]))
