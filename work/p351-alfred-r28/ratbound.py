"""Pandoro351: (a) the real bound |PY_rat| <= L holds on the RATIONAL cycle of every word (G-valid input), while the
residue d is large unless Delta | N: the decisive step is the lattice one. (b) word counts vs his 7835 / 5993."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from math import gcd
from small import Pop, words, analyse
from controls import cycle_data

allw = cop = 0
worst = Fr(0)
for K in range(2, 9):
    for S in range(K, 2 * K + 1):
        if not (3**K < 2**S < 4**K):
            continue
        for e in words(K, S):
            allw += 1
            if gcd(S, K) != 1:
                continue
            cop += 1
            t, h, H, rank, F = cycle_data(e, S, 1)
            D = 2**S - 3**K
            N = [sum(3 ** (K - 1 - k) * 2 ** (t[(i + k) % K] + S * ((i + k) // K) - t[i]) for k in range(K)) for i in range(K)]
            Ynum = [0] * K  # Y_rat * D, integer
            for i in range(K):
                Ynum[rank[i]] = F[rank[i]] * N[i]
            PYn = Pop(Ynum)
            L = analyse(e, S, 1)["L"]
            m = max(Fr(abs(v), D) for v in PYn) / L
            worst = max(worst, m)
print(f"words with 3^K<2^S<4^K, 2<=K<=8: {allw} (his 7835); coprime: {cop} (his 5993)")
print(f"max over coprime words of max_j |PY_rat,j| / L (d=1, rational cycles): {float(worst):.4f}  (<= 1: real bound holds for every word)")
