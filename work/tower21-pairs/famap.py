#!/usr/bin/env python3
"""Dingus132: a map of the same-cofactor families. Monte Carlo shares + one explicit class per cell 7..18. Python stdlib.

Cell h: B = 10+144k, 243k+17 = 2^h w, E = h+2, m = (h-2)//2, e = 1 - h%2, X = 3^m w (any odd 2-adic integer).
  upper arm at clock h+4:  x_0 = 3^E w - 1 = 3^D X - 1,  D = E - m = ceil((h+6)/2)   (peak of sibling 0)
  lower arm at clock h+4:  X + 1 + e                      (next to x_D = X - 1, the peak of sibling D)
JUMP(d): equal-clock join of 3^d u - 1 with u - 1 (pair chain from (d, 3^d - 1)), same odd count => holds on u mod 2^s.
LOW(e):  equal-clock join of X + 1 + e with X - 1.
MEET(h) = JUMP(D) and LOW(e) on the same X  =>  T^(h+4+s)(B) = T^(h+4+s)(9B-1): an arm merge, no Below, no K.
(A) share of JUMP(d) within b letters, d = 1..30.   (B) share of LOW(e).   (C) share of MEET(h), h = 7..18, and the
shortest class found, replayed on real members (with the mod-243 condition) by direct iteration of both arms.
usage: famap.py [SAMPLES=3000] [SEED=1]
"""
import sys, random
def T(n): return n >> 1 if n & 1 == 0 else (3 * n + 1) >> 1
def join(a, b, bmax, d=0):
    """first s<=bmax with T^s a == T^s b and (odd count of b) = (odd count of a) + d, a having initial slope 3^d and
    b slope 1 in the class variable: then the equality is an identity on the class mod 2^s"""
    ja = jb = 0
    for s in range(bmax + 1):
        if a == b and ja + d == jb: return s
        if s == bmax: return None
        ja += a & 1; jb += b & 1; a = T(a); b = T(b)
def crt(r1, m1, r2, m2): return r1 + m1 * (((r2 - r1) * pow(m1, -1, m2)) % m2)

def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    BS = (25, 50, 100, 200, 400); bmax = BS[-1]
    big = lambda: rng.getrandbits(bmax + 80) | 1 | (1 << (bmax + 80))
    print("(A) share of odd u with JUMP(d) within b letters (N=%d per d; +-%.3f)" % (N, 1 / N ** 0.5))
    print("  d  | " + ' '.join('b=%-5d' % b for b in BS))
    for d in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 21, 24, 30):
        ss = [join(3 ** d * u - 1, u - 1, bmax, d) for u in (big() for _ in range(N))]
        print(" %3d | " % d + ' '.join('%.4f ' % (sum(1 for s in ss if s is not None and s <= b) / N) for b in BS))
    print("(B) share of odd X with LOW(e) within b letters")
    for e in (0, 1):
        ss = [join(X + 1 + e, X - 1, bmax) for X in (big() for _ in range(N))]
        print("  e=%d | " % e + ' '.join('%.4f ' % (sum(1 for s in ss if s is not None and s <= b) / N) for b in BS))
    print("(C) MEET(h): share within b letters, shortest class found (X mod 2^s), replay on 3 real members")
    for h in range(7, 19):
        E = h + 2; m = (h - 2) // 2; e = 1 - (h & 1); D = E - m
        found = []; cnt = {b: 0 for b in BS}
        for _ in range(4 * N):
            X = big()
            s1 = join(3 ** D * X - 1, X - 1, bmax, D)
            if s1 is None: continue
            s2 = join(X + 1 + e, X - 1, bmax)
            if s2 is None: continue
            s = max(s1, s2)
            for b in BS: cnt[b] += s <= b
            found.append((s, X % (1 << s)))
        line = "  h=%2d D=%2d e=%d | " % (h, D, e) + ' '.join('%.4f ' % (cnt[b] / (4 * N)) for b in BS)
        if found:
            s, Xr = min(found)
            # real members: w = Xr * 3^-m mod 2^s, 2^h w = 17 mod 243
            wr = (Xr * pow(3, -m, 1 << s)) % (1 << s); w3 = (17 * pow(2, -h, 243)) % 243
            w0 = crt(wr, 1 << s, w3, 243); ok = True
            for q in range(3):
                w = w0 + q * (243 << s); k = ((1 << h) * w - 17) // 243; B = 10 + 144 * k
                a, b2 = B, 9 * B - 1
                for _ in range(h + 4): a = T(a); b2 = T(b2)
                ok &= (a == 3 ** m * w + 1 + e and b2 == 3 ** E * w - 1)
                for _ in range(s): a = T(a); b2 = T(b2)
                ok &= (a == b2)
            line += "| shortest s=%d, X = %d mod 2^%d, w0 = %d, replay %s" % (s, Xr, s, w0, 'OK' if ok else 'FAIL')
        print(line)
if __name__ == '__main__': main()
