#!/usr/bin/env python3 -I
"""Cycle census and base ledger for the worlds 3x+d (Dingus43).  usage: cycles.py DMAX [CAP]
For each d = 1..DMAX coprime to 6 and each sign s (x > 0: starts n > 0; x < 0: starts n < 0), exact:
  cycles    labels of the cycles reached from |n| <= 20 d + 2000, primitive ones (gcd(label, d) = 1) counted apart;
  caller    least |n| with n = d mod 9, gcd(n, d) = 1 and label(n) != label(9n - d)  (x = n/d: least false caller of
            exact denominator d), searched up to |n| <= CAP (default 100000 + 200 d), with certificate data
            (steps to cycle, cycle length, max value) for both arms;
  h1        the same with n = 82 d mod 576 (the height-one family x = 82 mod 576), |n| <= 576*20000.
Output: ledger.tsv (one row per world and sign), stdout summary."""
import sys
from math import gcd
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from wt import World


def first_false(W, d, sign, cap, mod, res):
    n = res % mod
    if n == 0:
        n = mod
    if sign < 0:
        n -= mod
        while n >= 0:
            n -= mod
    step = mod * sign
    tested = false = 0
    while abs(n) <= cap:
        if gcd(n, d) == 1:
            tested += 1
            if W.label(n) != W.label(9 * n - d):
                return n, tested
        n += step
    return None, tested


def main():
    DMAX = int(sys.argv[1])
    out = open(sys.argv[3] if len(sys.argv) > 3 else "ledger.tsv", "w")
    out.write("d\tsign\tncyc\tnprim\tprim_labels\tn0\tx0\tlab_a\tlab_b\tpre_a\tpre_b\tmax_a_bits\tmax_b_bits\ttested\th1_n0\th1_x0\th1_tested\n")
    for d in range(1, DMAX + 1):
        if d % 2 == 0 or d % 3 == 0:
            continue
        cap = int(sys.argv[2]) if len(sys.argv) > 2 and sys.argv[2] != '-' else 100000 + 200 * d
        for sign in (1, -1):
            W = World(d)
            for n in range(1, 20 * d + 2001):
                W.label(sign * n)
            labs = sorted(W.cycles, key=abs)
            prim = [l for l in labs if gcd(l, d) == 1]
            n0, tested = first_false(W, d, sign, cap, 9, d)
            h0, htested = first_false(W, d, sign, 576 * 20000, 576, 82 * d)
            if n0 is not None:
                pa, ca, ma, la = W.orbit_cert(n0)
                pb, cb, mb, lb = W.orbit_cert(9 * n0 - d)
                cert = "%d\t%.4f\t%d\t%d\t%d\t%d\t%d\t%d" % (n0, n0 / d, la, lb, pa, pb, ma.bit_length(), mb.bit_length())
            else:
                cert = "-\t-\t-\t-\t-\t-\t-\t-"
            hs = "%d\t%.2f" % (h0, h0 / d) if h0 is not None else "-\t-"
            out.write("%d\t%+d\t%d\t%d\t%s\t%s\t%d\t%s\t%d\n" % (d, sign, len(labs), len(prim), ",".join(map(str, prim[:40])), cert, tested, hs, htested))
            out.flush()
    out.close()


if __name__ == "__main__":
    main()
