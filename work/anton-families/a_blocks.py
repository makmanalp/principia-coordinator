#!/usr/bin/env python3
# Check of n-da17a6fc99 (common-prefix block cycle exclusion). stdlib only.
# Odd map S x=(3x+d)/2^e. Word = gaps e_0..e_{K-1}. Block form: g>=2 blocks of p gaps, common prefix u (p-1 gaps), final gaps b_i nonconstant.
import sys, itertools
from fractions import Fraction
def v2(n):
    c=0
    while n%2==0: n//=2; c+=1
    return c
def cycle_of_word(word,d):
    """return starting odd x (positive int) if cyclic gap word is an actual cycle of S in world d, else None"""
    K=len(word); N=sum(word); den=2**N-3**K
    if den==0: return None
    E=0; num=0
    for j,e in enumerate(word):
        num+=3**(K-1-j)*d*2**E; E+=e
    if num%den: return None
    x=num//den
    if x<=0 or x%2==0: return None
    y=x
    for e in word:
        t=3*y+d
        if t<=0 or v2(t)!=e: return None
        y=t>>e
    return x if y==x else None
def Hq(word,p):
    g=len(word)//p; bs=[word[i*p+p-1] for i in range(g)]
    U=sum(word[:p-1]); a=Fraction(sum(bs),g); q=U+a
    h=[Fraction(0)]
    for b in bs: h.append(h[-1]+b-a)
    h=h[:g]; m=min(h); H=max(h)-m
    return H,q
def block_forms(word):
    """yield p such that word (cyclic, some rotation) has block form; word given as a fixed rotation list; rotations handled by caller"""
    K=len(word)
    for p in range(1,K//2+1):
        if K%p: continue
        g=K//p
        blocks=[word[i*p:(i+1)*p] for i in range(g)]
        if any(b[:p-1]!=blocks[0][:p-1] for b in blocks): continue
        bs=[b[-1] for b in blocks]
        if len(set(bs))<2: continue
        yield p
def enum(Nmax,d,limit_cycle_only=True):
    """exhaustive over words in block form with total gap sum N<=Nmax; count hypotheses-satisfying, violators of H>q-p, and violators that are cycles"""
    stats=dict(words=0,viol=0,viol_cycles=[],cyc_all=[])
    def comps(total,parts):
        if parts==1:
            yield (total,); return
        for f in range(1,total-parts+2):
            for r in comps(total-f,parts-1): yield (f,)+r
    for p in range(1,Nmax+1):
        for g in range(2,Nmax//p+1):
            K=g*p
            if K>Nmax: break
            for U in range(p-1,Nmax):
                for u in (comps(U,p-1) if p>1 else [()]) if p>1 or U==0 else []:
                    # b_i: g values >=1 with sum<=Nmax-g*U, nonconstant, cyclic words counted per rotation (fine)
                    rem=Nmax-g*U
                    if rem<g: continue
                    for S in range(g,rem+1):
                        for bs in comps(S,g):
                            if len(set(bs))<2: continue
                            word=[]
                            for b in bs: word+=list(u)+[b]
                            stats['words']+=1
                            H,q=Hq(word,p)
                            if H<=q-p:
                                stats['viol']+=1
                                x=cycle_of_word(word,d)
                                if x: stats['viol_cycles'].append((p,tuple(word),x,str(H),str(q)))
                            elif cycle_of_word(word,d): stats['cyc_all'].append(tuple(word))
    return stats
if __name__=="__main__":
    Nmax=int(sys.argv[1]); 
    for d in map(int,sys.argv[2:]):
        s=enum(Nmax,d)
        print(f"d={d} Nmax={Nmax} hyp-words={s['words']} H<=q-p words={s['viol']} of which actual cycles={len(s['viol_cycles'])}; cycles with H>q-p: {len(s['cyc_all'])}")
        for t in s['viol_cycles'][:8]: print("   VIOLATOR cycle",t)
