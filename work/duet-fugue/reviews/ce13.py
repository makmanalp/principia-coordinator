"""Replay of n-e13f9f82aa section 5 table (own stdlib code, from the note's text)."""
from math import gcd
from fractions import Fraction as Fr
import sys
def run(q, s, p, r, n):
    K, S = 2*q - s, 2*p - r
    assert S*q - p*K == 1
    tau = Fr(1, 8)
    pos = [(i*S)//K for i in range(K)]
    eligible = [i for i in range(K) if 0 < Fr(i*S % K, K) < tau]
    z = 42; b = [0]*K
    for i in eligible:
        z = (1664525*z + 1013904223) % 2**32
        b[i] = z >> 31
    D = 2**S - 3**K
    out = {'K': K, 'S': S, 'n': n, 'eligible': len(eligible), 'moved': sum(b), 'bitsD': D.bit_length()}
    for name, bb in (('ref', [0]*K), ('chg', b)):
        ones = [pos[i] - bb[i] for i in range(K)]
        assert len(set(ones)) == K and ones == sorted(ones)
        R = sum(3**(K-1-i) * 2**ones[i] for i in range(K))
        g = gcd(R, D)
        # iterate odd numerators X_i = D x_i
        X = R; xs = []
        ok_exp = True
        for i in range(K):
            assert X % 2 == 1
            xs.append(X)
            e = (ones[(i+1) % K] - ones[i]) % S if i+1 < K else ones[0] + S - ones[K-1]
            if e not in (1, 2): ok_exp = False
            Y = 3*X + D
            assert Y % 2**e == 0
            X = Y >> e
        closed = (X == R)
        band = 4*max(xs) < 9*min(xs)
        word = ['0']*S
        for o in ones: word[o % S] = '1'
        w = ''.join(word); ww = w + w[:n]
        windows = len({ww[j:j+n] for j in range(S)})
        out[name] = dict(gcd=g, closed=closed, exp12=ok_exp, band=band, windows=windows, minfloor=min(xs)//D)
    return out
print(run(306, 53, 485, 84, 384))
sys.stdout.flush()
print(run(15601, 665, 24727, 1054, 512))
