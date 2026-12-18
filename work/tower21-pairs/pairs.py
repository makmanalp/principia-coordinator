#!/usr/bin/env python3
"""Dingus132: the failing heights of the tower-21 class as a closed rule, and the pair structure. Python stdlib.

Class: 3^(h-19) w = R (mod 2^50), 2^h w = 17 (mod 243); B = 10+144k, 243k+17 = 2^h w.
Lower arm at clock h+4: L = 3^m w + 1 + e, m = (h-2)//2, e = 1 - h%2 (landed/n-375b7a9257).
RULE (integer form).  Let j_s = number of odd letters among the first s letters of L (fixed by the class for s<=50).
  cash at prefix s  <=>  h + 4 + s >= bit_length(27*K * 3^(m + j_s))          (slope inequality K*slope(T^s L) <= slope(B))
  cell h FAILS      <=>  no s in 0..50 cashes.
This script (1) checks RULE against the exact test of split.py (value AND slope on the whole class) for h in HMIN..HMAX,
(2) prints the pair data: Y = 3^(17-a) R mod 2^50, lower arms Y+1 (h=2a+1) and Y+2 (h=2a+2), equal-clock merge
letter of X+1 and X+2 (as affine forms in X = Y mod 2^50), start bits and prefix minima.
usage: pairs.py [HMIN=19] [HMAX=130]
"""
import sys
from fractions import Fraction
from math import log2
K = 196609; R = 491007206725627; t = 50
def T(n): return n >> 1 if n & 1 == 0 else (3 * n + 1) >> 1
def Tn(n, j):
    for _ in range(j): n = T(n)
    return n
def crt(r1, m1, r2, m2): return r1 + m1 * (((r2 - r1) * pow(m1, -1, m2)) % m2)

def setup(h):
    wr = (R * pow(3, -(h - 19), 1 << t)) % (1 << t)
    w3 = (17 * pow(2, -h, 243)) % 243
    w0 = crt(wr, 1 << t, w3, 243); step = 243 << t
    Bof = lambda w: 10 + 144 * (((1 << h) * w - 17) // 243)
    B0, dB = Bof(w0), Bof(w0 + step) - Bof(w0)
    m = (h - 2) // 2; e = 1 - (h & 1)
    L0 = Tn(B0, h + 4); L1 = Tn(Bof(w0 + step), h + 4)
    assert L0 == 3 ** m * w0 + 1 + e and L1 - L0 == 3 ** m * step, h
    return dict(h=h, m=m, e=e, w0=w0, step=step, B0=B0, dB=dB, L0=L0, dL=L1 - L0)

def exact(c):
    """split.py's test: first prefix s<=50 with K*v <= B0 and K*dv <= dB; also the word and j_s"""
    v, dv = c['L0'], c['dL']; word = ''; js = [0]; best = None; bestslope = None
    for s in range(t + 1):
        if best is None and K * v <= c['B0'] and K * dv <= c['dB']: best = s
        if bestslope is None and K * dv <= c['dB']: bestslope = s
        if s == t: break
        if v & 1 == 0: v, dv, word = v >> 1, dv >> 1, word + '0'
        else: v, dv, word = (3 * v + 1) >> 1, 3 * dv >> 1, word + '1'
        js.append(word.count('1'))
    return best, bestslope, word, js

def rule(h, js):
    m = (h - 2) // 2
    for s in range(t + 1):
        if h + 4 + s >= (27 * K * 3 ** (m + js[s])).bit_length(): return s
    return None

def merge_letter(Y):
    """equal-clock merge of X+1 and X+2 for X = Y mod 2^50, as affine forms (p*X+q): first s<=50 with equal forms"""
    A = (Fraction(1), Fraction(1)); Bf = (Fraction(1), Fraction(2))
    for s in range(t + 1):
        if A == Bf: return s
        if s == t: break
        out = []
        for (p, q) in (A, Bf):
            val = p * Y + q  # integer for X=Y (denominators are powers of two dividing)
            assert val.denominator == 1
            if val.numerator & 1 == 0: out.append((p / 2, q / 2))
            else: out.append((3 * p / 2, (3 * q + 1) / 2))
        A, Bf = out
    return None

def main():
    hmin = int(sys.argv[1]) if len(sys.argv) > 1 else 19
    hmax = int(sys.argv[2]) if len(sys.argv) > 2 else 130
    lg3 = log2(3); fails = []; mism = 0; rows = {}
    for h in range(hmin, hmax + 1):
        c = setup(h); best, bestslope, word, js = exact(c); r = rule(h, js)
        if not (best == r == bestslope): mism += 1; print("MISMATCH", h, best, bestslope, r)
        start = log2(27 * K) + c['m'] * lg3 - (h + 4)
        drift = [js[s] * lg3 - s for s in range(t + 1)]
        rows[h] = (start, min(drift), drift.index(min(drift)), best, word, js[-1])
        if best is None: fails.append(h)
    print("exact failing set, h in [%d,%d]:" % (hmin, hmax), fails)
    print("RULE vs exact mismatches:", mism)
    print()
    print(" a | h odd: start  mindrift(s) cash@ | h even: start mindrift(s) cash@ | merge letter of X+1,X+2 | Y mod 16")
    for a in range((hmin - 1 + 1) // 2, hmax // 2):
        ho, he = 2 * a + 1, 2 * a + 2
        if ho not in rows or he not in rows: continue
        Y = (R * pow(3, 17 - a, 1 << t)) % (1 << t)
        co, ce = setup(ho), setup(he)
        assert (co['L0'] - 1 - Y) % (1 << t) == 0 and (ce['L0'] - 2 - Y) % (1 << t) == 0
        ml = merge_letter(Y)
        ro, re_ = rows[ho], rows[he]
        f = lambda x: 'FAIL' if x is None else '%4d' % x
        print("%2d | %3d %+6.2f %+6.2f(%2d) %s | %3d %+6.2f %+6.2f(%2d) %s | %s | %2d" % (
            a, ho, ro[0], ro[1], ro[2], f(ro[3]), he, re_[0], re_[1], re_[2], f(re_[3]), ml, Y % 16))
if __name__ == '__main__': main()
