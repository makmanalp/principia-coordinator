#!/usr/bin/env python3
"""Exact classification of back.c hits for C_2 (j=1 only here: x = 6B-1).
For each backward word: the class s = s0 mod 3^f of B = B0 + M s on which the relay exists, c, zone, replay.
usage: classify.py hitsfile [Fmax]"""
import sys, random, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from c2 import B0, M, T
K=196609
def solve(word, alpha, beta):
    """z = alpha + beta*s (s over naturals). Apply backward word; return (alpha_y, beta_y, s0, m) with s = s0 + m*t."""
    s0, m = 0, 1          # s = s0 + m t ; z = alpha + beta t (alpha,beta updated)
    for ch in word:
        if ch=='E': alpha, beta = 2*alpha, 2*beta
        else:
            if beta%3==0:
                if alpha%3!=2: return None
            else:
                t0 = ((2-alpha)*pow(beta,-1,3))%3
                alpha, beta = alpha+beta*t0, beta*3
                s0, m = s0+m*t0, m*3
            alpha, beta = (2*alpha-1)//3, 2*beta//3
    # impose y = 39 mod 576
    for mod in (64, 9):
        g = __import__('math').gcd(beta, mod); 
        if (39-alpha)%g: return None
        mm = mod//g
        if mm>1:
            t0 = (((39-alpha)//g)*pow(beta//g,-1,mm))%mm
            alpha, beta = alpha+beta*t0, beta*mm
            s0, m = s0+m*t0, m*mm
    return alpha, beta, s0, m
def main():
    rng=random.Random(7); Fmax=int(sys.argv[2]) if len(sys.argv)>2 else 99
    rows=[]
    for line in open(sys.argv[1]):
        jid, word, f = line.split(); f=int(f)
        if f>Fmax or not jid.endswith('_j1'): continue
        r = solve(word, 6*B0-1, 6*M)
        assert r, word
        ay, by, s0, m = r
        assert m==3**f, (m, f, word)
        i=len(word); o=word.count('O')
        # replay
        for t in [0,1,2]+[rng.randrange(2**200) for _ in range(5)]:
            s=s0+m*t; B=B0+M*s; y=ay+by*t; c=(y+1)//4
            assert y%576==39 and c%144==10 and c<B
            w=y
            for k in range(i):
                w=T(w); assert w>y
            assert w==6*B-1==T(4*B-1)
            assert y.bit_length()-i+1<=(4*B-1).bit_length()
        # zones (asymptotic, exact integers): y/B -> 6*2^i/3^o
        num, den = 6*2**i, 3**o
        if num*K < den: zone='paid'          # y <= B/K : ordinary paid ancestor
        elif num*K < 4*den: zone='strip1'    # c <= B/K < y
        elif num*K < 8*den: zone='strip2'    # B/K < c <= 2B/K : c even, c/2 in wallet
        else: zone='relay'
        rows.append((f, i, o, zone, s0, m, word))
    return rows
if __name__=="__main__":
    rows=main()
    import collections
    Fm=max(r[0] for r in rows); top=3**Fm
    print("hits",len(rows),"all replayed OK; max free digits",Fm)
    for zs in (('paid',),('strip1',),('strip2',),('relay',),('strip1','strip2','relay'),('paid','strip1','strip2','relay')):
        cov=set(); cnt=collections.Counter()
        for f,i,o,z,s0,m,w in rows:
            if z in zs:
                cnt[f]+=1
                cov.update(range(s0, top, m))
        print(zs, "classes by free digits", sorted(cnt.items()), "union density in C_2 = %d/3^%d = %.4e"%(len(cov),Fm,len(cov)/top))
    for r in sorted(rows)[:12]: print(r[:6], r[6])
