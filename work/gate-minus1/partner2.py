#!/usr/bin/env python3 -I
"""Dingus49: same search as partner.py, by 3-adic digit DFS (fast).  For each exponent a and length n the
target is c_p = R mod 3^(o+2), R = 2^a A1 - 3^o; since c_p = 2^(k_o) + 3(2^(k_(o-1)) + 3(...)), each
level fixes the parity of k_i (2^k = R mod 3) and dies when R = 0 mod 3.  Profile prefix: odd positions
1,3,4,7 (beta = 50 mod 256, i.e. c = 2098 mod 2304 on the thread).
usage: partner2.py O [--lo L] [--rmin R] [--free]   (keeps a-(n-1) >= L; prints helpers with r >= R)"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from partner import A, S, A1, PRE, lower_fate
sys.setrecursionlimit(10000)
def arg(name, default):
    return int(sys.argv[sys.argv.index(name) + 1]) if name in sys.argv else default
def main():
    o = int(sys.argv[1]); lo = arg("--lo", -3); rmin = arg("--rmin", -6); free = "--free" in sys.argv
    pre = () if free else PRE
    start = 0 if free else 8
    nfree = o - len(pre) - 1          # free middle positions, in [start, n-2]
    amax = 0
    while 2 ** (amax + 1) * 3 ** (34 - o) <= (S << 30): amax += 1
    out = []; stats = {}; nodes = 0
    pre_sum = [0] * (len(pre) + 1)    # value of the prefix tail in the nested form
    def finish(R, pos, a, n):
        # remaining digits: prefix positions (descending), then R must vanish mod 9
        for k in reversed(pre):
            if R % 3 != (1 if k % 2 == 0 else 2): return
            R = (R - (1 << k)) // 3
        if R % 9: return
        pos = pre + tuple(reversed(pos))
        cp = 0
        for i, k in enumerate(pos): cp += 3 ** (o - 1 - i) << k
        c0 = (A1 << a) - cp
        assert c0 % 3 ** o == 0
        c0 //= 3 ** o
        if not (0 < c0 < (A << 30)): return
        assert c0 % 9 == 1
        tag, n1, o1 = lower_fate(cp, o)
        stats[tag] = stats.get(tag, 0) + 1
        if tag != "-1": return
        r = a - o - (n1 - o1) + 2
        stats["r%+d" % r] = stats.get("r%+d" % r, 0) + 1
        if r >= rmin:
            out.append((r, o, n, a, n1, o1, c0 % 2304, c0, 2 ** a * 3 ** (34 - o), ",".join(map(str, pos))))
    def dfs(R, kmax, left, pos, a, n):
        nonlocal nodes
        nodes += 1
        if left == 0:
            finish(R, pos, a, n); return
        m = R % 3
        if m == 0: return
        k = kmax if (kmax % 2 == 0) == (m == 1) else kmax - 1
        while k >= start + left - 1:
            dfs((R - (1 << k)) // 3, k - 1, left - 1, pos + [k], a, n)
            k -= 2
    for a in range(0, amax + 1):
        R0 = (A1 << a) - 3 ** o
        for n in range(max(start + nfree + 1, len(pre) + 1), a + 1 - lo + 1):
            k = n - 1
            m = R0 % 3
            if m == 0 or (k % 2 == 0) != (m == 1): continue
            dfs((R0 - (1 << k)) // 3, k - 1, nfree, [k], a, n)
    print("# o=%d free=%s lo=%d amax=%d nodes=%d stats=%s" % (o, free, lo, amax, nodes, sorted(stats.items())))
    print("# r o n a n' o' c0mod2304 c0 slope oddpos")
    for t in sorted(out, reverse=True): print(*t)
main()
