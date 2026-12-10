import sys
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from hc import *
from math import log2,log
from fractions import Fraction as Fr
K=196609
def live(n):
    x=n
    for i in range(n.bit_length()):
        x=T(x)
        if x<n: return i+1
    return 0
print("== (a) base progression: E over the complete bit-length horizon, cofactors 0..199")
dead=[]
for cof in range(200):
    r=check(96,429,176,408,cof=cof,verbose=False)
    s=live(r['n'])
    if s: dead.append((cof,s,r['n'].bit_length()))
print("E fails at cofactors (cof, first step below n, bits):",dead[:12],"count",len(dead),"/200")
assert pow(2,408,3**7)*152%3**7==3**7-1
print("2^408*152 = -1 mod 3^7 ok; ord: t = 408 mod 1458 forced")
print("== (b) transfer to other cells: t' = 408 mod 2*3^(M-1), M=8")
base=check(96,429,176,408,verbose=False); lam0=base['lam']
M=8; per=2*3**(M-1)
def choose(h,j,lo=lam0):
    Lodd=2+1+(h+2)+(j-1); L=h+j+7
    lr=Lodd*log2(3)-L+log2(64/243)
    out=[]
    s=0
    while len(out)<1 and s<4000:
        t=408+per*s; s+=1
        if t<lr+5: continue
        # d minimal with lam>2/3
        d=int((t-lr+log2(2/3))/log2(1.5))-1
        while lr+d*log2(1.5)-t<=log2(2/3): d+=1
        lam=2**(lr+d*log2(1.5)-t)
        if float(lo)+1e-6<lam<1-1e-6 and d>=M: out.append((t,d,lam))
    return out[0]
tried=0
for (h,j) in [(96,18),(97,30),(96,430),(120,537),(131,19)]:
    t,d,lam=choose(h,j)
    r=check(h,j,d,t)
    assert r['lam']>=lam0 and r['lam']<1
    for s in range(0,80):
        assert (base['x']<<s)%3**M==(r['x']<<s)%3**M
        assert (base['x']<<s)%2**(s+256+100)==(r['x']<<s)%2**(s+256+100)
        assert Fr(r['x']<<s,r['n'])>=Fr(base['x']<<s,base['n'])
    print("   contact run 2^s x, s<80: residues mod 3^8 and mod 2^(s+356) equal to base; heights >= base")
# count of admissible t in the class for one cell
h,j=96,18; Lodd=2+1+(h+2)+(j-1); L=h+j+7; lr=Lodd*log2(3)-L+log2(64/243)
good=tot=0
for s in range(1,20001):
    t=408+per*s
    fr=((t-lr+log2(2/3))/log2(1.5))
    d=int(fr)+1
    lam=2**(lr+d*log2(1.5)-t)
    assert 2/3<lam<1.0000001
    tot+=1; good+= lam>=float(lam0)
print("cell (96,18): fraction of t'=408+4374s, s<=20000 with lam'>=lam0:",good/tot," predicted",log(1/float(lam0))/log(1.5))
