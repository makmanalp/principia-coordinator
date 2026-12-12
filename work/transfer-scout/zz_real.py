#!/usr/bin/env python3
"""Dingus27 round 2 (stdlib, exact integers). Zigzag payments of B = 82+576h with helper filters taken from the
price table of old as READ in n-93046c6e88 (not re-derived from Lean by me):
  mode size : any helper c < B                      (round-1 control)
  mode row  : helper c = 82 mod 288, any size       (necessary for every buyer: off row 314, old(c) >= M*L*c, L > 2^77)
  mode rowlt: helper c = 82 mod 288 and c < B       (necessary for a marked buyer, old(B) = B, since old(c) >= c)
A payment is a path B = p0 ~ q1 -E- p1 ~ q2 -E- ... p_m ~ 9B-1, each E-edge used forwards (q=c, p=9c-1, eps=+1)
or backwards (q=9c-1, p=c, eps=-1); class-uniform iff the lag vectors (step diff, odd-step diff) sum to that of 9x-1.
Asserts the charge law D(B) = sum eps_i D(c_i) on every payment found.
usage: zz_real.py N bits mode K maxm [nodecap]"""
import sys, random
from collections import Counter
def T(n): return n >> 1 if n % 2 == 0 else (3 * n + 1) >> 1
def W(n):
    s = t = 0
    while n != 1:
        if n & 1: t += 1
        n = T(n); s += 1
    return s - 2 * t
def D(n): return W(9 * n - 1) - W(n) - 4
def orbit(n, K):
    out = []; s = t = 0
    for _ in range(K + 1):
        out.append((n, s, t))
        if n & 1: t += 1
        n = T(n); s += 1
    return out
class Budget(Exception): pass
def partners(p, K, B, mode, cnt):
    """admissible helper uses reachable from point p: yields (c, eps, nextpoint, lag) with lag = lag of q relative to p"""
    prev = None
    for n, j, tj in orbit(p, K):
        stack = [(n, 0, 0)]
        while stack:
            v, i, a = stack.pop()
            cnt[0] += 1
            if cnt[0] > cnt[1]: raise Budget()
            if v != p:
                if mode == 'size':
                    if v < B: yield v, 1, 9 * v - 1, (i - j, a - tj)
                    if v % 9 == 8 and (v + 1) // 9 < B: yield (v + 1) // 9, -1, (v + 1) // 9, (i - j, a - tj)
                else:
                    if v % 288 == 82 and (mode == 'row' or v < B): yield v, 1, 9 * v - 1, (i - j, a - tj)
                    if v % 2592 == 737 and (mode == 'row' or (v + 1) // 9 < B): yield (v + 1) // 9, -1, (v + 1) // 9, (i - j, a - tj)
            if i < K:
                w = 2 * v
                if w != prev: stack.append((w, i + 1, a))
                if w % 3 == 1:
                    q = (w - 1) // 3
                    if q & 1 and q != prev: stack.append((q, i + 1, a + 1))
        prev = n
def closes(p, acc, oAB, K):
    for y, i, a in orbit(p, K):
        if y in oAB:
            j, b = oAB[y]
            return (acc[0] + j - i, acc[1] + b - a) == (0, -2)
    return False
def search(p, acc, used, m, B, oAB, K, mode, cnt):
    if m == 0: return used if closes(p, acc, oAB, K) else None
    for c, eps, nxt, lag in partners(p, K, B, mode, cnt):
        if c == B or any(c == u[0] for u in used): continue
        r = search(nxt, (acc[0] + lag[0], acc[1] + lag[1] - 2 * eps), used + [(c, eps, lag)], m - 1, B, oAB, K, mode, cnt)
        if r is not None: return r
    return None
if __name__ == "__main__":
    N, bits, mode, K, maxm = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
    cap = int(sys.argv[6]) if len(sys.argv) > 6 else 30_000_000
    random.seed(27)
    hs = [random.getrandbits(bits) | (1 << bits) for _ in range(N)]
    paid = Counter(); over = 0; ex = []
    for h in hs:
        B = 82 + 576 * h; oAB = {}
        for v, s, t in orbit(9 * B - 1, K): oAB.setdefault(v, (s, t))
        for m in range(0, maxm + 1):
            cnt = [0, cap]
            try: r = search(B, (0, 0), [], m, B, oAB, K, mode, cnt)
            except Budget: over += 1; break
            if r is not None:
                assert D(B) == sum(e * D(c) for c, e, _ in r), ("charge law fails", B, r)
                paid[m] += 1
                if m and len(ex) < 8: ex.append((h % 64, h % 27, [(e, l, round(c / B, 4)) for c, e, l in r]))
                break
    cum = 0; line = []
    for m in range(maxm + 1):
        cum += paid[m]; line.append("m<=%d: %d (%.3f)" % (m, cum, cum / N))
    print("mode=%s K=%d N=%d  %s  budget-cut %d  [charge law asserted on all %d payments]" % (mode, K, N, "  ".join(line), over, cum), flush=True)
    for e in ex: print("   ex h%%64=%d h%%27=%d %s" % e, flush=True)
