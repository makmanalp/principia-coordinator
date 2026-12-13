#!/usr/bin/env python3
"""words.py -- Pandoro56, backlog #123.  Exact integers, stdlib only.
For each concrete integer B (from follow.c output or an input list): the parity words of B and 9B-1 under
T (odd: (3x+1)/2, even: x/2), the first coalescence of the two integer trajectories (first value common to both,
with the step counts i, j and the odd counts), the step at which each arm first drops below B/324 (resp. the
thresholds of n-80d9ed8bb8), and the 'synchronous merge' test: T^i(B) = T^i(9B-1) with o_B(i) = o_U(i) + 2, which
is the integer shadow of the census status 'merged' (equal labels after the same number of forced steps).
Usage: python3 -I words.py FOLLOW_OUT.tsv OUT.tsv
"""
import sys

def T(x):
    return (3*x + 1)//2 if x & 1 else x//2

def traj(x, cap=100000):
    seen = {}; out = []; o = 0; i = 0
    while x not in seen and i < cap:
        seen[x] = (i, o); out.append(x)
        if x == 1: break
        if x & 1: o += 1
        x = T(x); i += 1
    return seen, out

def coalesce(B):
    sB, tB = traj(B); sU, tU = traj(9*B - 1)
    for j, y in enumerate(tU):
        if y in sB:
            i, oB = sB[y]; _, oU = sU[y]
            return y, i, j, oB, oU
    return None

def word(x, n):
    w = []
    for _ in range(n):
        w.append('1' if x & 1 else '0'); x = T(x)
    return ''.join(w)

def drop(x, thr, n=100000):
    """first step i with T^i(x) * thr <= x0 ... here: first i with T^i(x) <= x0/thr (integer test thr*T^i <= x0)."""
    x0 = x
    for i in range(n):
        if thr*x <= x0: return i
        x = T(x)
    return -1

def main():
    rows = [l.split() for l in open(sys.argv[1]) if not l.startswith('#')]
    rows = [[r[6], r[0], str(int(r[1]) + int(r[2])*int(r[3])), r[4], r[5]] for r in rows]
    seenB = set(); out = open(sys.argv[2], 'w')
    out.write('# B\tcoal_value\tcoal_over_B\ti_B\tj_U\to_B\to_U\tsync\tdropB_324\tdropU_324B\tsigma_B\tsigma_U\todd_B\todd_U\tdelta\n')
    for r in rows:
        if len(r) < 5: continue
        B = int(r[2])
        if B in seenB: continue
        seenB.add(B)
        c = coalesce(B)
        y, i, j, oB, oU = c
        sync = int(i == j and oB == oU + 2)
        dB = drop(B, 324)
        # the upper arm is settled when it reaches <= B/324, i.e. 9B-1 has dropped by about 2916
        x = 9*B - 1; dU = -1
        for k in range(100000):
            if 324*x <= B: dU = k; break
            x = T(x)
        def tot(x):
            n = o = 0
            while x != 1:
                if x & 1: o += 1
                x = T(x); n += 1
            return n, o
        sB, oBt = tot(B); sU, oUt = tot(9*B - 1)
        out.write('%d\t%d\t%.6g\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\n' % (B, y, y/B, i, j, oB, oU, sync, dB, dU, sB, sU, oBt, oUt, oBt - oUt))
    out.close()

if __name__ == '__main__':
    main()
