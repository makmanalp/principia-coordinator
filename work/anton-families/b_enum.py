#!/usr/bin/env python3
# Task 1: words meeting the VARIABLE-ENDING hypotheses (g>=2 blocks of p gaps, common first p-r gaps, 1<=r<=p/16, endings vary in order+total,
# not all endings equal as lists), world d=1. Exact test: is the cyclic gap word an actual cycle (a_blocks.cycle_of_word)? Count H<=q-p violators.
# stdlib only. Usage: b_enum.py p r G  (prefix gaps over {1,2}, endings: lists of r gaps in 1..E)
import sys, itertools, random
from fractions import Fraction
from a_blocks import cycle_of_word
def Hq_blocks(totals, U_total_prefix, p):
    g=len(totals); q=Fraction(sum(totals),g); h=[Fraction(0)]
    for t in totals: h.append(h[-1]+t-q)
    h=h[:g]; return max(h)-min(h), q
def run(p,r,g,E,prefixes,d=1,maxends=None):
    ends=list(itertools.product(range(1,E+1),repeat=r))
    st=dict(words=0,viol=0,viol_cyc=0,hyp_ok_cyc=0)
    for pre in prefixes:
        U=sum(pre)
        for combo in itertools.product(ends,repeat=g):
            if len(set(combo))<2: continue
            if combo[0]!=min(combo): continue   # cut down rotations/symmetry a little (still many dups; fine)
            word=list(pre)*0
            for e in combo: word+=list(pre)+list(e)
            st['words']+=1
            tot=[U+sum(e) for e in combo]
            H,q=Hq_blocks(tot,U,p)
            c=cycle_of_word(word,d)
            if H<=q-p:
                st['viol']+=1
                if c: st['viol_cyc']+=1
            elif c: st['hyp_ok_cyc']+=1
    return st
if __name__=="__main__":
    p,r,g,E,npre,seed=map(int,sys.argv[1:7]); d=int(sys.argv[7]) if len(sys.argv)>7 else 1
    assert 1<=r<=p/16 and p>=16 and g>=2
    rnd=random.Random(seed)
    if (p-r)<=14: prefixes=list(itertools.product((1,2,3),repeat=p-r))[:npre] if 3**(p-r)<=npre else None
    else: prefixes=None
    if prefixes is None:
        prefixes=[tuple(rnd.choice((1,1,2,2,3)) for _ in range(p-r)) for _ in range(npre)]
    s=run(p,r,g,E,prefixes,d)
    print(f"d={d} p={p} r={r} g={g} endings<= {E} prefixes={len(prefixes)}: hyp-words={s['words']} H<=q-p violators={s['viol']} violator-cycles={s['viol_cyc']} cycles with H>q-p={s['hyp_ok_cyc']}")
