#!/usr/bin/env python3
"""Small exact facts used in MEMO.md.  Stdlib only."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ctl

def pools():
    # the used helper pools of three closed 3x+1 forests (derived data in work/world-toolkit/pools): every helper is
    # a caller X + Y t with X = 1 mod 9 and 9 | Y, so no helper, arm or forced image is ever a multiple of 3
    base = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "world-toolkit", "pools")
    for fn in ("k18_used817.tsv", "R201_BAplus_used1040.tsv", "R329_BA_used1438.tsv"):
        n = bad = 0
        for line in open(os.path.join(base, fn)):
            p = line.split("\t")
            if len(p) < 2 or not p[0].lstrip("-").isdigit(): continue
            X, Y = int(p[0]), int(p[1]); n += 1
            if X % 9 != 1 or Y % 9 != 0: bad += 1
        print("pool %-28s helpers %5d, not (X = 1 mod 9 and 9 | Y): %d" % (fn, n, bad))

def planted_agree(N=200000):
    c31 = ctl.MAPS["c31"]
    for k in (1, 2, 3):
        mp = ctl.planted(k); Q = 3 ** k; bad = 0
        for n in range(1, N + 1):
            if n % 3 == 0: continue
            x = y = n
            for _ in range(40):
                x, y = c31.step(x), mp.step(y)
                if x != y or x % 3 == 0: bad += 1; break
        print("planted q = 3^%d: n <= %d prime to 3, 40 steps: orbits differ from 3x+1 or meet 3Z in %d cases" % (k, N, bad))

def false_pairs(name, Ns=(10**3, 10**4, 10**5, 10**6)):
    mp = ctl.MAPS[name]; fate = ctl.Fate(mp)
    cnt = 0; first = []; out = []; N = max(Ns); prev = fate(1)
    for n in range(1, N + 1):
        cur = fate(n + 1)
        if cur != prev:
            cnt += 1
            if len(first) < 6: first.append((n, prev, cur))
        prev = cur
        if n in Ns: out.append((n, cnt))
    print("%s false adjacent pairs (n, n+1): %s; first: %s" % (name, ", ".join("n<=%d: %d" % t for t in out), first))
    return fate

def pow2(fate, K=120):
    f = [k for k in range(1, K + 1) if fate(2 ** k) != fate(2 ** k + 1)]
    print("ouro: (2^k, 2^k+1) false for %d of k = 1..%d; true at k = %s" % (len(f), K, [k for k in range(1, K + 1) if k not in f]))

if __name__ == "__main__":
    pools(); planted_agree()
    f = false_pairs("ouro"); pow2(f)
    false_pairs("c51", Ns=(10**3, 10**4, 10**5))
    false_pairs("mat", Ns=(10**3, 10**4, 10**5))
