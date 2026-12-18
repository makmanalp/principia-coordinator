#!/usr/bin/env python3
"""Dingus129: the landed class of SameCofactorCashTwentyOne at shallow cells 19 <= h <= 80. Python stdlib.

Class: 3^(h-19) w = R (mod 2^50), R = 491007206725627, 2^h w = 17 (mod 243); B = 10+144k, 243k+17 = 2^h w.
Upper arm (any h >= 19): T^(2+E+50)(9B-1) = T^(E-21+50)(U_21), U_21 = 2^(h-19) w - 1, K U_21 <= B.
Lower arm: L = T^(h+4)(B) = 3^m w + 1 + e. The class fixes w mod 2^50, hence the next 50 letters of L.
For each h: least s <= 50 with K*T^s(L) <= B on the WHOLE class (value at the least member and slope), if any;
otherwise the exact share of the class cashed with at most X extra letters (DFS over further bits of w).
Then exact replay on members and the ray-0 membership test of S (as verify.py of dingus127: fuel = bit length).
usage: shallow.py [X=16] [MEMBERS=40]
"""
import sys
from fractions import Fraction
K = 196609; R = 491007206725627; t = 50; delta = 21
def T(n): return n >> 1 if n & 1 == 0 else (3 * n + 1) >> 1
def Tn(n, j):
    for _ in range(j): n = T(n)
    return n
def in_S_ray0(B):
    n = 4 * B - 1
    if B < 154: return False
    x = n
    for _ in range(n.bit_length() + 1):
        if 0 < x < n: return False
        x = T(x)
    return True
def crt(r1, m1, r2, m2): return r1 + m1 * (((r2 - r1) * pow(m1, -1, m2)) % m2)

def cell(h, X, MEM):
    E = h + 2
    wr = (R * pow(3, -(E - delta), 1 << t)) % (1 << t)
    w3 = (17 * pow(2, -h, 243)) % 243
    w0 = crt(wr, 1 << t, w3, 243); step = 243 << t
    Bof = lambda w: 10 + 144 * (((1 << h) * w - 17) // 243)
    B0, dB = Bof(w0), Bof(w0 + step) - Bof(w0)
    # lower arm value at clock h+4 and its slope in n (w = w0 + step*n)
    L0, dL = Tn(B0, h + 4), Tn(Bof(w0 + step), h + 4) - Tn(B0, h + 4)
    m = (h - 2) // 2; e = 1 - (h & 1)
    assert L0 == 3 ** m * w0 + 1 + e and dL == 3 ** m * step
    # walk the 50 fixed letters of L
    v, dv, mod = L0, dL, step      # T^s(L(n)) = v + dv*n, exact while 2^s | 2^50
    best = None
    for s in range(0, t + 1):
        if K * v <= B0 and K * dv <= dB: best = s; break
        if s == t: break
        assert dv % 2 == 0
        if v & 1 == 0: v, dv = v >> 1, dv >> 1
        else: v, dv = (3 * v + 1) >> 1, 3 * dv >> 1
    share = None
    if best is None:
        # DFS over further bits: state (v, dv, depth); dv is now odd*... : n = n0 + 2^depth * n'
        share = Fraction(0); stack = [(v, dv, 0, 0)]   # value at n-residue, slope per unit of 2^depth, depth, residue
        while stack:
            v, dv, d, r = stack.pop()
            # here T^(50+d)(L) = v + dv*n' for n = r + 2^d n' ; B = B0 + dB*r + dB*2^d n'
            if K * v <= B0 + dB * r and K * dv <= dB << d:
                share += Fraction(1, 1 << d); continue
            if d == X: continue
            for bit in (0, 1):
                vv = v + dv * bit; dd = 2 * dv
                if vv & 1 == 0: vv, dd = vv >> 1, dd >> 1
                else: vv, dd = (3 * vv + 1) >> 1, 3 * dd >> 1
                stack.append((vv, dd, d + 1, r + (bit << d)))
    # replay on members that are cashed with s<=50 (best) : identities + S test
    ok = tot = inS = 0
    if best is not None:
        for n in range(MEM):
            w = w0 + step * n; B = Bof(w)
            U = (1 << E) * w - 1; Ud = (1 << (E - delta)) * w - 1
            good = Tn(9 * B - 1, 2) == U and Tn(U, E + t) == Tn(Ud, E - delta + t) and K * Ud <= B and Ud > 0
            good = good and K * Tn(B, h + 4 + best) <= B
            tot += 1; ok += good; inS += in_S_ray0(B)
    return best, share, ok, tot, inS, w0.bit_length()

def main():
    X = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    MEM = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    whole = []; part = []
    print(" h  lower-arm letters s (whole class) | else share of class with <=%d more letters | replay ok/tot | in S (ray 0) | bits(w0)" % X)
    for h in range(19, 96):
        best, share, ok, tot, inS, bl = cell(h, X, MEM)
        if best is not None:
            whole.append(h)
            print("%3d  s=%2d  replay %d/%d  inS %d/%d  bits(w0)=%d" % (h, best, ok, tot, inS, tot, bl))
        else:
            part.append(h)
            print("%3d  none<=50; share with <=%d extra letters = %.4f  bits(w0)=%d" % (h, X, float(share), bl))
    print("whole class cashed (some s<=50):", whole)
    print("needs more letters:", part)
main()
