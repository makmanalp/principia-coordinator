#!/usr/bin/env python3
"""Quasi-block bound (Gormless13).  Exact integers.
Ballot words of length Lam (prefix 111011, o_i >= mo[i] = least o with 3^o >= 2^i).  O = mo[Lam].
Node (r,h): a ballot prefix of length Lam-r with O-h ones.  Its cylinder is n = n_p + 2^(Lam-r) t, 0 <= t < 2^r.
Row-zero members of the full cylinder (top bit, n = 3 mod 9): fl(r) or fl(r)+1, fl = floor(2^(r-1)/9) (r=0: 0 or 1);
their indices a form an AP with unit step mod 3^8, so the certified ones number between Gmin(r) and Gmax(r) (gmm.txt).
For each node we bound, by the two-letter recursion AND by 'full cylinder minus the other part':
  D = #row-zero ballot members, C = #certified row-zero ballot members, XD, XC = same for the non-ballot words of the cylinder.
usage: quasi.py LMIN LMAX [RMAX]"""
import sys
from fractions import Fraction
GMIN={};GMAX={};FL={}
for line in open(__file__.rsplit('/',1)[0]+"/gmm.txt"):
    r,a,b,c=map(int,line.split()); GMIN[r]=a; GMAX[r]=b; FL[r]=c
FULL={r:(FL[r],FL[r]+1,GMIN[r],GMAX[r]) for r in FL}   # Dlo,Dhi,Clo,Chi of a full cylinder
def back(pat,RMAX):
    """pat[r] = O - mo[Lam-r] for r=0..RMAX (pat[0]=0): node (r,h) is alive iff h <= pat[r].
    returns dict h -> (Dlo,Dhi,Clo,Chi) for r=RMAX, h>=1 alive; h<=0 is FULL[RMAX]."""
    Z=(0,0,0,0)
    prev={}  # r=0: only h<=0 alive
    def get(tab,r,h):  # (ballot bounds, nonballot bounds)
        if h<=0: return FULL[r],Z
        return tab[h]
    for r in range(1,RMAX+1):
        cur={}
        for h in range(1,pat[r]+1):
            b1,x1=get(prev,r-1,h-1)
            if h<=pat[r-1]: b0,x0=get(prev,r-1,h)
            else: b0,x0=Z,FULL[r-1]
            S=[b1[i]+b0[i] for i in range(4)]; X=[x1[i]+x0[i] for i in range(4)]; F=FULL[r]
            B=(max(S[0],F[0]-X[1]),min(S[1],F[1]-X[0]),max(S[2],F[2]-X[3]),min(S[3],F[3]-X[2]))
            XX=(max(X[0],F[0]-S[1]),min(X[1],F[1]-S[0]),max(X[2],F[2]-S[3]),min(X[3],F[3]-S[2]))
            # cross constraints: certified <= all, and uncertified members of a part <= uncertified members of the full cylinder
            B=(B[0],B[1],max(B[2],B[0]-(F[1]-F[2])),min(B[3],B[1])); XX=(XX[0],XX[1],max(XX[2],XX[0]-(F[1]-F[2])),min(XX[3],XX[1]))
            B=(B[0],B[1],max(B[2],F[2]-XX[3]),B[3]); XX=(XX[0],XX[1],max(XX[2],F[2]-B[3]),XX[3])
            cur[h]=(B,XX)
        prev=cur
    return {h:v[0] for h,v in prev.items()}
def main():
    LMIN=int(sys.argv[1]); LMAX=int(sys.argv[2]); RMAX=int(sys.argv[3]) if len(sys.argv)>3 else 40
    mo=[0]*(LMAX+2); o=0; p3=1; p2=1
    for j in range(LMAX+2):
        while p3<p2: o+=1; p3*=3
        mo[j]=o; p2*=2
    cur={5:1}; cache={}; out=[]
    for j in range(7,LMAX+1):
        nx={}; need=mo[j]
        for oo,c in cur.items():
            if oo>=need: nx[oo]=nx.get(oo,0)+c
            nx[oo+1]=nx.get(oo+1,0)+c
        cur=nx
        Lam=j+RMAX
        if Lam<LMIN or Lam>LMAX: continue
        O=mo[Lam]; pat=tuple(O-mo[Lam-r] for r in range(RMAX+1))
        if pat not in cache: cache[pat]=back(pat,RMAX)
        tab=cache[pat]; num=0; den=0; F=FULL[RMAX]
        for oo,c in cur.items():
            h=O-oo
            if h<=0: num+=c*F[2]; den+=c*F[1]
            else:
                t=tab.get(h)
                if t: num+=c*t[2]; den+=c*t[1]
        out.append((Lam,num,den))
    return out,len(cache)
if __name__=="__main__":
    out,npat=main()
    us=[(Fraction(n,d),L) for L,n,d in out]
    print("patterns",npat,"Lam %d..%d: min u %.5f at %d, max u %.5f at %d, mean %.5f; share u>0.135005: %.4f"%(out[0][0],out[-1][0],min(us)[0],min(us)[1],max(us)[0],max(us)[1],sum(float(u) for u,_ in us)/len(us),sum(u>Fraction(135005,10**6) for u,_ in us)/len(us)))
