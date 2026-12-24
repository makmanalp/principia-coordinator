# Separation / window lemma checks. own code (Sonata)
import math, sys
from math import gcd
def christoffel(K, L):
    # balanced word of length K with L ones (lower Christoffel-like mechanical word)
    return [ ((i+1)*L)//K - (i*L)//K for i in range(K) ]
def N_of(word):
    # T^K(n) = (3^L n + N)/2^K for n following word
    num3 = 1; N = 0; p2 = 1
    for b in word:
        if b: N = 3*N + p2; num3 *= 3
        p2 *= 2
    return N
def rots(w): return [w[i:]+w[:i] for i in range(len(w))]
def cyc_complexity(w, r):
    K=len(w); ww=w+w+w
    while len(ww) < K + r: ww += w
    return len({tuple(ww[i:i+r]) for i in range(K)})
def rstar(w):
    K=len(w); r=1
    while cyc_complexity(w,r) < K: r+=1
    return r
print("Christoffel words: K L  D=2^K-3^L  log2(Nmax-Nmin)  log2(Nmin) K-2  r*")
for (K,L) in [(8,5),(19,12),(27,17),(46,29),(65,41),(84,53),(149,94),(233,147),(317,200),(485,306)]:
    if gcd(K,L)!=1: continue
    w=christoffel(K,L); Ns=[N_of(r) for r in rots(w)]
    D=2**K-3**L
    print(K,L, "log2|D|=%.1f"%math.log2(abs(D)), "%.2f"%math.log2(max(Ns)-min(Ns)), "%.2f"%math.log2(min(Ns)), K-2, rstar(w), "Nmax/Nmin=%.3f"%(max(Ns)/min(Ns)))
