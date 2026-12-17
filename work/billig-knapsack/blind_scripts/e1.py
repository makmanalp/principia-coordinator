# E1: exhaustive census of N mod D over all words (a_0=0), small k. stdlib only.
import sys, math
from itertools import combinations
from collections import Counter
def census(k,m):
    D = 2**k - 3**m
    aD = abs(D)
    C = math.comb(k-1,m-1)
    p3 = [3**(m-1-i) for i in range(m)]
    occ = Counter()
    zeros = []
    for rest in combinations(range(1,k), m-1):
        N = p3[0]
        for i,a in enumerate(rest,1):
            N += p3[i] << a
        r = N % aD
        occ[r] += 1
        if r == 0: zeros.append((N//D,(0,)+rest))
    return D,C,occ,zeros
def main(K):
    print("k m D C C/|D| distinct_res zero_words expZeroWords maxocc  cycles(s values)")
    for k in range(2,K+1):
        for m in range(1,k+1):
            D = 2**k-3**m
            if D == 0: continue
            C = math.comb(k-1,m-1)
            if C > 6_000_000: continue
            aD=abs(D)
            # only keep near-critical or small: ratio C/|D| > 1e-4
            if C/aD < 1e-3: continue
            D,C,occ,zeros = census(k,m)
            svals = sorted(set(z[0] for z in zeros))
            print(k,m,D,C,"%.4g"%(C/aD),len(occ),len(zeros),"%.3g"%(C/aD),max(occ.values()), svals[:12])
main(int(sys.argv[1]))
