#!/usr/bin/env python3 -I
"""Dingus49: thread-aimed helpers inside the landed ticket catalogue (principia/affine/data/catalogue.tsv,
589 Interior/Direct classes x mod y, y = 2^s 3^m), for the power-window thread u = 3^34 v + A1 -> 0.

c(v) = (2^a u - c_p)/3^o as in partner.py.  Class membership for every v: y | slope = 2^a 3^(34-o),
beta = x mod 2^s (the first s parities of the word are those of x) and c_p = 2^a A1 - 3^o x mod 3^(o+m).
3-adic digit DFS over the free odd positions >= s.  Each survivor is re-priced with the package's own
Shield.fit (residue 2098 mod 2304, not Raised, class, budget 2^30) and its lower fate / ladder shift r computed.
usage: partner3.py CATALOGUE.tsv PART NPARTS [--fmax F] [--lo L] [--cap NODES]   (stdlib; run under pypy3 for speed)"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from partner import A, S, A1, lower_fate
from math import gcd
sys.setrecursionlimit(10000)
RAISED = ((1522, 2304), (370, 4608), (2674, 9216), (6010930, 9437184))
def fit(X, Y, cls, E=30):          # copy of principia.affine.pools.Low2304.fit (checked against it in check_fit.py)
    x, y, st = cls
    if X % 2304 != 2098 or Y % 2304: return "low"
    if any((X - h) % gcd(Y, P) == 0 for h, P in RAISED): return "raised"
    if not (Y % y == 0 and (X - x) % y == 0 and X >= st): return "class"
    if not (0 < X < (A << E) and 0 < Y <= (S << E)): return "budget"
    return ""
def val(n, p):
    k = 0
    while n % p == 0: n //= p; k += 1
    return k
def arg(name, default):
    return int(sys.argv[sys.argv.index(name) + 1]) if name in sys.argv else default
def main():
    path, part, nparts = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    fmax = arg("--fmax", 9); lo = arg("--lo", -3); cap = arg("--cap", 20000000)
    only = arg("--only", 0)
    cat = []
    for line in open(path):
        if line.startswith("#") or not line.strip(): continue
        x, y, st, rec = line.rstrip("\n").split("\t")
        cat.append((int(x), int(y), int(st), rec))
    cat.sort(key=lambda c: (val(c[1], 2) + 2 * val(c[1], 3), c[0]))
    print("# r o n a lower n' o' X Y class receipt oddpos   (r = ladder shift; Q(c) <-> E_(d+r)(w); Q(B) <-> E_(d-2)(w))", flush=True)
    for ci, (x, y, st, rec) in enumerate(cat):
        if ci % nparts != part: continue
        if only and x != only: continue
        s, m = val(y, 2), val(y, 3)
        assert y == 2 ** s * 3 ** m
        if x % gcd(y, 2304) != 2098 % gcd(y, 2304): continue
        pre = []; z = x
        for i in range(s):
            if z % 2: pre.append(i); z = (3 * z + 1) // 2
            else: z //= 2
        op = len(pre); t0 = time.time(); nodes = 0; found = 0; capped = False
        for F in range(1, fmax + 1):
            o = op + F
            if o + m > 34 or capped: break
            amax = 0
            while 2 ** (amax + 1) * 3 ** (34 - o) <= (S << 30): amax += 1
            x3 = 3 ** o * x
            def finish(R, pos, a, n):
                for k in reversed(pre):
                    if R % 3 != (1 if k % 2 == 0 else 2): return 0
                    R = (R - (1 << k)) // 3
                if R % 3 ** m: return 0
                pos2 = tuple(pre) + tuple(reversed(pos))
                cp = 0
                for i, k in enumerate(pos2): cp += 3 ** (o - 1 - i) << k
                X = (A1 << a) - cp
                assert X % 3 ** o == 0
                X //= 3 ** o
                Y = 2 ** a * 3 ** (34 - o)
                why = fit(X, Y, (x, y, st))
                if why: return 0
                tag, n1, o1 = lower_fate(cp, o)
                r = a - o - (n1 - o1) + 2 if tag == "-1" else "."
                print(r, o, n, a, tag, n1, o1, X, Y, "%d:%d:%d" % (x, y, st), rec, ",".join(map(str, pos2)), flush=True)
                return 1
            def dfs(R, kmax, left, pos, a, n):
                nonlocal nodes, found
                nodes += 1
                if left == 0:
                    found += finish(R, pos, a, n); return
                mm = R % 3
                if mm == 0: return
                k = kmax if (kmax % 2 == 0) == (mm == 1) else kmax - 1
                while k >= s + left - 1:
                    dfs((R - (1 << k)) // 3, k - 1, left - 1, pos + [k], a, n)
                    k -= 2
            for a in range(max(s, 8), amax + 1):
                R0 = (A1 << a) - x3
                mm = R0 % 3
                if mm == 0: continue
                for n in range(s + F, a + 1 - lo + 1):
                    k = n - 1
                    if (k % 2 == 0) != (mm == 1): continue
                    dfs((R0 - (1 << k)) // 3, k - 1, F - 1, [k], a, n)
                if nodes > cap: capped = True; break
        print("# class %d (%d mod 2^%d 3^%d, %s): prefix odds %d, F<=%d%s, nodes %d, priced helpers on 0: %d, %.0fs"
              % (ci, x, s, m, rec, op, F, " CAPPED" if capped else "", nodes, found, time.time() - t0), flush=True)
main()
