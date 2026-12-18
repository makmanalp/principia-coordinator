#!/usr/bin/env python3
"""Dingus131: the open cells of the tower-21 class (h = 19-22, 25, 26, 30, 33-36, 49, 50, 78). Python stdlib.

Class: 3^(h-19) w = R (mod 2^50), 2^h w = 17 (mod 243); B = 10+144k, 243k+17 = 2^h w; members w = w0 + 243*2^50*n.
Lower arm: L = T^(h+4)(B) = 3^m w + 1 + e, m = (h-2)//2, e = 1 - h%2.  After the 50 letters fixed by the class,
T^(h+54)(B) = a + d*n with d odd, so every further letter is free: a binary tree over the bits of n.
A node (depth D, residue r mod 2^D of n) is CASHED when K*value <= B and K*slope <= dB*2^D on the whole node.
Prints per cell: log2 of the ratio K*L/B along the fixed word (start, min, end), then leaves per depth and the
exact uncashed share at depths X; with --leaves H X, the leaf table (depth, residue, letters, value, slope).
usage: split.py [XMAX=20] | split.py --leaves H X
"""
import sys
from fractions import Fraction
from math import log2
K = 196609; R = 491007206725627; t = 50; delta = 21
def T(n): return n >> 1 if n & 1 == 0 else (3 * n + 1) >> 1
def Tn(n, j):
    for _ in range(j): n = T(n)
    return n
def crt(r1, m1, r2, m2): return r1 + m1 * (((r2 - r1) * pow(m1, -1, m2)) % m2)

def setup(h):
    E = h + 2
    wr = (R * pow(3, -(E - delta), 1 << t)) % (1 << t)
    w3 = (17 * pow(2, -h, 243)) % 243
    w0 = crt(wr, 1 << t, w3, 243); step = 243 << t
    Bof = lambda w: 10 + 144 * (((1 << h) * w - 17) // 243)
    B0, dB = Bof(w0), Bof(w0 + step) - Bof(w0)
    L0, L1 = Tn(B0, h + 4), Tn(Bof(w0 + step), h + 4)
    m = (h - 2) // 2; e = 1 - (h & 1)
    assert L0 == 3 ** m * w0 + 1 + e and L1 - L0 == 3 ** m * step
    return dict(h=h, w0=w0, step=step, B0=B0, dB=dB, L0=L0, dL=L1 - L0, m=m, e=e, wr=wr, Bof=Bof)

def fixed_word(c):
    """walk the 50 fixed letters; return word, list of log2(K*slope/dB) per prefix, first cashing prefix"""
    v, dv = c['L0'], c['dL']; B0, dB = c['B0'], c['dB']
    word = ''; ratios = [log2(K * dv / dB)]; best = None
    for s in range(t + 1):
        if best is None and K * v <= B0 and K * dv <= dB: best = s
        if s == t: break
        assert dv % 2 == 0
        if v & 1 == 0: v, dv, word = v >> 1, dv >> 1, word + '0'
        else: v, dv, word = (3 * v + 1) >> 1, 3 * dv >> 1, word + '1'
        ratios.append(log2(K * dv / dB))
    return word, ratios, best, v, dv

def tree(c, v, dv, X):
    """DFS over the free bits of n. returns leaves [(D, r, v, dv)] and uncashed share per depth"""
    B0, dB = c['B0'], c['dB']
    leaves = []; open_at = [0] * (X + 1)
    stack = [(v, dv, 0, 0)]
    while stack:
        v, dv, D, r = stack.pop()
        if K * v <= B0 + dB * r and K * dv <= dB << D:
            leaves.append((D, r, v, dv)); continue
        open_at[D] += 1
        if D == X: continue
        for bit in (0, 1):
            vv = v + dv * bit; dd = 2 * dv
            if vv & 1 == 0: vv, dd = vv >> 1, dd >> 1
            else: vv, dd = (3 * vv + 1) >> 1, 3 * dd >> 1
            stack.append((vv, dd, D + 1, r + (bit << D)))
    return leaves, open_at

OPEN = [19, 20, 21, 22, 25, 26, 30, 33, 34, 35, 36, 49, 50, 78]
def main():
    if len(sys.argv) > 1 and sys.argv[1] == '--leaves':
        h, X = int(sys.argv[2]), int(sys.argv[3]); c = setup(h)
        word, ratios, best, v, dv = fixed_word(c)
        leaves, open_at = tree(c, v, dv, X)
        for D, r, vv, dd in sorted(leaves):
            # replay on three members of the leaf
            for q in range(3):
                n = r + (q << D); w = c['w0'] + c['step'] * n; B = c['Bof'](w)
                x = Tn(B, h + 4 + t + D)
                assert x == vv + dd * q and K * x <= B and x > 0, (h, D, r, q)
            print(h, D, r, h + 4 + t + D)
        return
    X = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    print("cell: log2(K*L/B) at clock h+4 | min over the 50 fixed letters (at s) | after 50 | fixed word of L")
    for h in OPEN:
        c = setup(h); word, ratios, best, v, dv = fixed_word(c)
        assert best is None
        mn = min(ratios); 
        print("h=%2d m=%2d e=%d  start %+6.2f  min %+6.2f (s=%2d)  end %+6.2f  odd=%d  %s" % (h, c['m'], c['e'], ratios[0], mn, ratios.index(mn), ratios[-1], word.count('1'), word))
    print()
    print("cell: leaves by depth D=1..; uncashed share at X = 4, 8, 12, 16, 20 (exact, share of the class)")
    for h in OPEN:
        c = setup(h); word, ratios, best, v, dv = fixed_word(c)
        leaves, open_at = tree(c, v, dv, X)
        byD = [0] * (X + 1)
        for D, r, _, _ in leaves: byD[D] += 1
        sh = lambda x: 1 - sum(Fraction(byD[D], 1 << D) for D in range(x + 1))
        nrep = 0
        for D, r, vv, dd in leaves[:400]:
            n = r; w = c['w0'] + c['step'] * n; B = c['Bof'](w)
            x = Tn(B, h + 4 + t + D); assert x == vv and K * x <= B and x > 0
            n = r + (5 << D); w = c['w0'] + c['step'] * n; B = c['Bof'](w)
            x = Tn(B, h + 4 + t + D); assert x == vv + 5 * dd and K * x <= B
            nrep += 2
        print("h=%2d leaves/depth %s | open share: %s | #leaves<=8: %d <=12: %d <=%d: %d (replayed %d)" % (
            h, byD[1:13], ' '.join('%.4f' % float(sh(x)) for x in (4, 8, 12, 16, 20) if x <= X),
            sum(byD[:9]), sum(byD[:13]), X, len(leaves), nrep))
if __name__ == '__main__': main()
