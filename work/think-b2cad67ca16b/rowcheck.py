#!/usr/bin/env python3
"""Per-row checks of descent.tsv on negative members. usage: rowcheck.py descent.tsv J
(1) symbolic: endpoint m = rho*n + beta (exact Fractions); negative descent |m|<|n| for ALL j<=-1
    iff rho<1 and it holds at j=-1 (the negative member nearest 0) [|n|-|m| = (1-rho)|n|+beta is increasing in |n|].
(2) sample j=-1..-J: guards, failing compare uses per row."""
import sys
from fractions import Fraction as Fr
from collections import Counter
sys.path.insert(0,'.')
from negflow import step, cyc, failing   # negflow runs its main on import unless guarded
COEF={'H':(Fr(1,2),0),'D':(2,0),'O':(Fr(3,2),Fr(1,2)),'I':(Fr(2,3),Fr(-1,3)),'G':(9,-1),'R':(Fr(1,9),Fr(1,9)),'A':(4,1),'J':(Fr(1,4),Fr(-1,4))}
J=int(sys.argv[2])
rowsl=[l.split() for l in open(sys.argv[1])]
bad_rho=0; nondesc=[]; guardbad=0; st=Counter(); nofail=[]; signbad=0; fixedpts=Counter()
uses=0;fails=0; lemma_viol=0; posparent=0
for r,h,w in rowsl:
    r=int(r);h=int(h)
    rho,beta=Fr(1),Fr(0)
    for ch in w:
        a,b=COEF[ch]; rho,beta=a*rho,a*beta+b
    if not rho<1: bad_rho+=1
    n1=4*(r-h)+3   # j=-1
    assert n1<0
    m1=rho*n1+beta
    if not abs(m1)<abs(n1): nondesc.append((n1,m1,r,h))
    # every negative non-descending member: (1-rho)|n|+beta<=0
    if beta<0:
        lim=-beta/(1-rho)  # |n|<=lim non-descending
        j=-1
        while abs(4*(r+h*j)+3)<=lim:
            fixedpts[(4*(r+h*j)+3, rho*(4*(r+h*j)+3)+beta)]+=1; j-=1
    if 'G' not in w and 'R' not in w: continue
    st['cmp_rows']+=1; rf=0; ru=0
    for j in range(-1,-J-1,-1):
        n=4*(r+h*j)+3; x=n; nf=0
        for ch in w:
            y,g,par=step(x,ch)
            if not g: guardbad+=1; break
            if y>=0: signbad+=1
            if par is not None:
                ru+=1
                if par>0: posparent+=1
                elif failing(par): nf+=1
            x=y
        rf+=nf
        if cyc(n)!=cyc(x):
            st['changed']+=1
            if nf==0: lemma_viol+=1
        st['samples']+=1
    uses+=ru; fails+=rf
    if rf==0: nofail.append((r,h,w))
print('rows',len(rowsl),'rho>=1:',bad_rho,'rows whose j=-1 member does not descend:',nondesc)
print('all non-descending negative members (n,endpoint):',dict(fixedpts))
print('sampled',dict(st),'J',J,'guard failures',guardbad,'nonnegative intermediates',signbad,'positive parents',posparent)
print('compare uses',uses,'failing',fails,'share %.4f'%(fails/uses),'lemma violations',lemma_viol)
print('compare rows with no failing use in',J,'negative members:',len(nofail))
for r,h,w in nofail[:12]: print('  ',r,h,w)
