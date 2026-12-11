#!/usr/bin/env python3
"""Exact-integer replay for small bit lengths Lam (brute force over n = 39 mod 576, 2^(Lam-1) <= n < 2^Lam):
 (1) Live(n) [n <= T^i n, i <= Lam]  <=>  ballot word [3^{o_i} >= 2^i, i <= Lam]      (no exceptions expected)
 (2) every live n lies in exactly the block predicted (prefix first reaching 3^o >= 2^Lam), and
     #(Z cap C) >= sum_R K(R) G(R, Lam-R),   #Z <= denominator bound of blocks.py
 (3) monotone-survival lemma: N_j(o+1)*(o-4) >= N_j(o)*(j-o-1) for all stored j,o  (reference C(j-6,o-5): prefix 111011 fixed).
usage: replay.py LAM_MAX"""
import sys
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import blocks as B
cov=[int(c) for c in open("covered.txt").read().strip()]
def T(x): return (3*x+1)>>1 if x&1 else x>>1
for Lam in range(20,int(sys.argv[1])+1):
    Z=0; ZC=0; bad=0; byR={}
    O=B.mo[Lam]
    for n in range((1<<(Lam-1))//576*576+39,1<<Lam,576):
        if n<(1<<(Lam-1)): continue
        x=n; o=0; live=True; ballot=True; first=None
        for i in range(1,Lam+1):
            if x&1: o+=1
            x=T(x)
            if x<n: live=False
            if 3**o<2**i: ballot=False
            if first is None and o>=O: first=i
            if not live and not ballot: break
        if live!=ballot: bad+=1
        if live:
            Z+=1; c=cov[((n-39)//576)%6561]; ZC+=c
            R=Lam-first; byR[R]=byR.get(R,(0,0)); byR[R]=(byR[R][0]+1,byR[R][1]+c)
    u,c,t,ms,den=B.report(Lam)
    num=0
    for R in range(0,Lam-8):
        m=Lam-R
        if O-1>=B.mo[m-1]: num+=B.rows[m-1].get(O-1,0)*B.Gf(R,m)
    ok=(bad==0 and num<=ZC and Z<=den)
    print("Lam",Lam,"Z",Z,"Z in C",ZC,"(%.4f)"%(ZC/Z),"| block lower bound",num,"| Z upper bound",den,"| live!=ballot:",bad,"OK" if ok else "FAIL")
    # per-block check: blocks of reserve R>=4: counts between floor/ceil
    for R,(z,zc) in sorted(byR.items()):
        if R>=5:
            K=B.rows[Lam-R-1].get(O-1,0)
            assert K*(2**(R-1)//9)<=z<=K*(-(-2**(R-1)//9)), (R,K,z)
            assert zc>=K*B.Gf(R,Lam-R)
# lemma check
cnt=0
for j,row in B.rows.items():
    for o,c in row.items():
        if o+1 in row:
            assert row[o+1]*(o-4)>=c*(j-o-1); cnt+=1
print("monotone-survival lemma checked on",cnt,"pairs (j,o), j <=",max(B.rows))
