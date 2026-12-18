#!/usr/bin/env python3
"""Dingus134: exact word counts for JUMP(delta) at small depth (no Monte Carlo). Python stdlib.
A(delta, t) = number of z-words of length t whose pair chain from (0, delta, 3^delta-1) is absorbed exactly at letter t.
Exact 2-adic share within L letters = sum_{t<=L} A(delta,t)/2^t.  States that cannot be absorbed by LMAX are pruned
(b - a falls by at most one per letter), so the counts are exact for t <= LMAX.
usage: exact.py DELTA LMAX [CAP]   -- also prints one shortest word (z letters, first letter first) and its class
"""
import sys
from chain import stepc, P3, T
def run(delta, LMAX, cap=4_000_000):
    cur = {(0, delta, P3[delta] - 1): (1, 0)}      # state -> (count, one word as int with first letter = bit 0)
    res = {}; first = None
    for t in range(1, LMAX + 1):
        nxt = {}
        for (a, b, c), (n, wd) in cur.items():
            for pz in (0, 1):
                s = stepc(a, b, c, pz)
                if s == (0, 0, 0):
                    res[t] = res.get(t, 0) + n
                    if first is None: first = (t, wd | (pz << (t - 1)))
                    continue
                if abs(s[1] - s[0]) > 1 + (LMAX - t) - 1: continue
                if s in nxt: nxt[s] = (nxt[s][0] + n, nxt[s][1])
                else: nxt[s] = (n, wd | (pz << (t - 1)))
        cur = nxt
        if len(cur) > cap: print("cap hit at t=%d (%d states)" % (t, len(cur))); break
        if t % 4 == 0: print("  t=%d states=%d absorbed so far=%s" % (t, len(cur), sorted(res.items())), file=sys.stderr)
    return res, first
if __name__ == "__main__":
    delta = int(sys.argv[1]); LMAX = int(sys.argv[2]); cap = int(sys.argv[3]) if len(sys.argv) > 3 else 4_000_000
    res, first = run(delta, LMAX, cap)
    print("delta=%d LMAX=%d  A(t): %s" % (delta, LMAX, sorted(res.items())))
    sh = 0.0
    for t in sorted(res): sh += res[t] / 2 ** t
    print("exact share within %d letters: %.3e" % (LMAX, sh))
    if first:
        t, wd = first
        # class of z mod 2^t from its word: z = sum of bits solved letter by letter
        r = 0
        for i in range(t):                       # choose bit i of r so that letter i of T^i(r) equals word bit i
            x = r
            for _ in range(i): x = T(x)
            if (x & 1) != ((wd >> i) & 1): r += 1 << i
        inv = pow(P3[delta], -1, 1 << t); u = ((r + 1) * inv) % (1 << t)
        a, bb = P3[delta] * u - 1, u - 1; ja = jb = 0
        for _ in range(t): ja += a & 1; jb += bb & 1; a = T(a); bb = T(bb)
        print("shortest: t=%d  u mod 2^%d = %d  check T^t(3^d u-1)==T^t(u-1): %s  odd letters z:%d y:%d" % (t, t, u, a == bb, ja, jb))
