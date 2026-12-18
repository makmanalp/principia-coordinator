#!/usr/bin/env python3
"""Dingus132: open share of a cell at depth D as a pure word count (Terras bijection), and a random-word model.

(1) For cell h of the tower-21 class, after the 50 fixed letters the lower arm is a + d*n with d odd, so the next D
letters of the lower arm run over all 2^D words exactly once as n runs mod 2^D (Terras 1976 Thm 1.2 / Everett 1977).
Node cashes at extra depth s' iff  h+4+50+s' >= bit_length(27K*3^(m+j50+j'))  (slope inequality).
So open share at depth D = N(D)/2^D, N(D) = #{D-words with no cashing prefix}.  Compare with split.py's exact tree.
(2) Random-word model for the fixed 50 letters: p(h) = share of all 2^50 words with no cashing prefix.
usage: shares.py
"""
import sys, importlib.util, os
from math import log2
from fractions import Fraction
here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("pairs", os.path.join(here, "pairs.py")); P = importlib.util.module_from_spec(spec); spec.loader.exec_module(P)
K = P.K

def survivors(N0, M0, D):
    """number of words of length 0..D with no prefix s (incl. s=0) such that N0+s >= bit_length(27K*3^(M0+j)).
    returns list cnt[0..D] of survivor counts"""
    if N0 >= (27 * K * 3 ** M0).bit_length(): return [0] * (D + 1)
    cur = {0: 1}; out = [1]
    for s in range(1, D + 1):
        nxt = {}
        for j, c in cur.items():
            for jj in (j, j + 1):
                if N0 + s >= (27 * K * 3 ** (M0 + jj)).bit_length(): continue
                nxt[jj] = nxt.get(jj, 0) + c
        cur = nxt; out.append(sum(cur.values()))
    return out

def main():
    OPEN = [19, 20, 21, 22, 25, 26, 30, 33, 34, 35, 36, 49, 50, 78]
    print("(1) open share by word count vs split.py tree (depths 4, 8, 12, 16)")
    sys.path.insert(0, os.path.join(here, "..", "tower21-split"))
    spec2 = importlib.util.spec_from_file_location("split", os.path.join(here, "..", "tower21-split", "split.py"))
    S = importlib.util.module_from_spec(spec2); spec2.loader.exec_module(S)
    bad = 0
    for h in OPEN:
        c = P.setup(h); best, bs, word, js = P.exact(c)
        cnt = survivors(h + 4 + 50, c['m'] + js[-1], 16)
        cs = S.setup(h); w_, r_, b_, v, dv = S.fixed_word(cs); leaves, open_at = S.tree(cs, v, dv, 16)
        ok = all(cnt[D] == open_at[D] for D in range(17)); bad += (not ok)
        print("h=%2d  word-count shares %s  tree agrees at every depth 0..16: %s" % (
            h, ' '.join('%.4f' % (cnt[D] / 2 ** D) for D in (4, 8, 12, 16)), ok))
    print("mismatching cells:", bad)
    c = P.setup(78); best, bs, word, js = P.exact(c)
    cnt = survivors(78 + 54, c['m'] + js[-1], 4000)
    print("cell 78 share at depth D:", ' '.join('%d:%.3g' % (D, cnt[D] / 2 ** D) for D in (20, 50, 100, 200, 400, 800, 1600, 3200, 4000)))
    print("  decay exponent -log2(share ratio)/dD on [3200,4000]: %.5f  (Lagarias 1985 Thm D: eta = 1-H(1/log2 3) = 0.05004)" % (
        -(log2(cnt[4000]) - 4000 - log2(cnt[3200]) + 3200) / 800))
    print("  growth of the open node count: log2 N(4000)/4000 = %.5f" % (log2(cnt[4000]) / 4000))
    print()
    print("(2) random-word model: p(h) = P(uniform 50-letter word has no cashing prefix)")
    tot = {}; ps = {}
    for h in range(19, 83):
        m = (h - 2) // 2
        ps[h] = Fraction(survivors(h + 4, m, 50)[50], 2 ** 50)
    print(' '.join('%d:%.3f' % (h, float(ps[h])) for h in range(19, 83)))
    for lo, hi in ((19, 55), (56, 80), (19, 80)):
        e = sum(float(ps[h]) for h in range(lo, hi + 1))
        obs = len([h for h in OPEN if lo <= h <= hi])
        print("  heights %d..%d: expected failures %.2f, observed %d" % (lo, hi, e, obs))
    pn = 1.0
    for h in range(56, 81): pn *= (1 - float(ps[h]))
    print("  P(no failure at all in 56..80) = %.3f ; p(78) = %.4f ; P(at most one failure in 56..80) = %.3f" % (
        pn, float(ps[78]), pn * (1 + sum(float(ps[h]) / (1 - float(ps[h])) for h in range(56, 81)))))
if __name__ == '__main__': main()
