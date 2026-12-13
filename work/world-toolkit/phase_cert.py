#!/usr/bin/env python3 -I
"""Phase component certificate (Dingus43, own code, exact integers).  Credit: the phase criterion is DreamingOfClouds'
AC Thm 4 (AC.md §5, with AC Lemma 3) (github.com/DreamingOfClouds/collatz-ray40-witness, closure-theory/, read as data), as restated
by Pandoro63 (n-1ed7945285); this file is an independent implementation in "tangent" form.

Tangent map: DT(x, s) = (T x, s/2) for x even, ((3x+1)/2, 3s/2) for x odd.  An affine form g(t) = X + Y t at a point t0
is the pair (g(t0), Y).  Two forms have a common forced-step image on some cylinder around a rational t0 iff their pairs
have a common DT-image (equal value and equal slope).  Invariant: follow x to the reference point c* of its cycle
(least |.|), in u steps with o odd ones; s* = Y 3^o / 2^u = 2^al 3^be rho (rho prime to 6).  One lap multiplies s* by
3^k / 2^p (cycle length p, k odd points), so  psi = (cycle, al mod p, be + k floor(al / p), rho)  is a complete
invariant of the DT grand orbit.  Phase graph at t0: vertices psi-values, one edge per helper (psi of f ~ psi of 9f-1).
  phase test: psi(B) and psi(9B-1) in different components  <=>  no cylinder around t0 ever closes over the pool
  (=> by the abstract lemma for DT; <= for walk certificates with unbounded depth and clocks, AC Thm 4 (AC.md §5)).
The cycle test of comp_cert.py is its image under psi -> cycle; the truth test is weaker still.

usage: phase_cert.py pools POOL A S WORLDS N [--sizes ...] [--shuffles 5] [--tag NAME] [--json F]
       phase_cert.py never TABLE.tsv.gz POOLDIR A S       (DoC's rational NEVER points, pool-wide over POOLDIR/<pool>.tsv.gz)"""
import gzip
import json
import random
import sys
from fractions import Fraction
from math import gcd
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from wt import read_pool, parse_int
from comp_cert import find


class PWorld:
    def __init__(self, d, lim=1 << 21):
        self.d, self.lim, self.memo, self.cyc = d, lim, {}, {}

    def info(self, n):
        """(label, steps to the reference point, odd steps among them)."""
        d, memo = self.d, self.memo
        path, seen, x = [], {}, n
        while x not in memo:
            if x in seen:
                cyc = path[seen[x]:]
                L = len(cyc)
                i0 = min(range(L), key=lambda i: abs(cyc[i]))
                lab = cyc[i0]
                self.cyc[lab] = (L, sum(y & 1 for y in cyc))
                o = 0
                memo[lab] = (lab, 0, 0)
                for s in range(1, L):
                    y = cyc[(i0 - s) % L]
                    o += y & 1
                    memo[y] = (lab, s, o)
                break
            seen[x] = len(path)
            path.append(x)
            x = (3 * x + d) >> 1 if x & 1 else x >> 1
        lim = self.lim
        res = memo[x] if x in memo else None
        keep = {}
        for y in reversed(path):
            if y in memo:
                res = memo[y]
                continue
            res = (res[0], res[1] + 1, res[2] + (y & 1))
            if -lim < y < lim:
                memo[y] = res
            keep[y] = res
        return memo[n] if n in memo else keep[n]

    def psi(self, n, al, be, rho):
        lab, u, o = self.info(n)
        p, k = self.cyc[lab]
        al, be = al - u, be + o
        m = al // p
        return (lab, al - m * p, be + m * k, rho)


def split(Y):
    al = be = 0
    while Y % 2 == 0:
        Y //= 2
        al += 1
    while Y % 3 == 0:
        Y //= 3
        be += 1
    return al, be, Y


def edges_at(W, d, j, A, S, H, HS):
    """buyer (psi0, psi1) and helper edges at t0 = j/d; world integers n = d X + Y j, arm 9n - d with slope 9Y."""
    def pair(X, sp):
        n = d * X + (sp[3]) * j
        return W.psi(n, sp[0], sp[1], sp[2]), W.psi(9 * n - d, sp[0], sp[1] + 2, sp[2])
    return pair(A, split(S) + (S,)), [pair(X, hs) for (X, Y), hs in zip(H, HS)]


def kconn(edges, a0, a1, proj=lambda v: v):
    """least prefix length joining proj(a0), proj(a1); len+1 if never; 0 if equal."""
    a0, a1 = proj(a0), proj(a1)
    if a0 == a1:
        return 0
    p = {a0: a0, a1: a1}
    for i, (u, v) in enumerate(edges):
        u, v = proj(u), proj(v)
        if u == v:
            continue
        for w in (u, v):
            if w not in p:
                p[w] = w
        ru, rv = find(p, u), find(p, v)
        if ru != rv:
            p[ru] = rv
            if find(p, a0) == find(p, a1):
                return i + 1
    return len(edges) + 1


def kfalse(edges, a0, a1):
    if a0[0] == a1[0]:
        return 0
    return next((i + 1 for i, (u, v) in enumerate(edges) if u[0] != v[0]), len(edges) + 1)


CYC = lambda v: v[0]


def never(table, pooldir, A, S):
    pts = {}
    for line in gzip.open(table, "rt"):
        w = line.rstrip("\n").split("\t")
        if w[0] != "pool":
            pts.setdefault((w[0], w[2]), (w[1], w[4], w[5], w[6]))
    pools, tot = {}, {"points": 0, "Qfalse": 0, "truth": 0, "cycle": 0, "phase": 0, "theirs": 0}
    for (pool, t0), (pt, fates, q, pure) in sorted(pts.items()):
        if pool not in pools:
            H = read_pool("%s/%s.tsv.gz" % (pooldir, pool))
            pools[pool] = (H, [split(Y) + (Y,) for X, Y in H])
        H, HS = pools[pool]
        t = Fraction(t0)
        W = PWorld(t.denominator)
        (a0, a1), edges = edges_at(W, t.denominator, t.numerator, A, S, H, HS)
        n = len(H)
        r = {"truth": a0[0] != a1[0] and kfalse(edges, a0, a1) > n, "cycle": kconn(edges, a0, a1, CYC) > n, "phase": kconn(edges, a0, a1) > n}
        theirs = q == "F" and "1" in pure.split("/")
        tot["points"] += 1
        tot["Qfalse"] += a0[0] != a1[0]
        tot["theirs"] += theirs
        for k in r:
            tot[k] += r[k]
        assert (a0[0] != a1[0]) == (q == "F"), "Q differs from the table"
        print("%s %-10s t0=%s Q %s | pool %d, false helpers %d | truth %s cycle %s PHASE %s | their effective-N1 %s | psi arms (cyc %s, %d, K %d) / (cyc %s, %d, K %d)"
              % (pool, pt, t0, q, n, sum(1 for u, v in edges if u[0] != v[0]), "Y" if r["truth"] else "-", "Y" if r["cycle"] else "-", "Y" if r["phase"] else "-",
                 "Y" if theirs else "-", Fraction(a0[0], t.denominator), a0[1], a0[2], Fraction(a1[0], t.denominator), a1[1], a1[2]))
        sys.stdout.flush()
    print("TOTAL %s" % tot)


def pools_mode(a, opt):
    H = read_pool(a[0])
    HS = [split(Y) + (Y,) for X, Y in H]
    A, S, N = parse_int(a[1]), parse_int(a[2]), int(a[4])
    n = len(H)
    sizes = [k for k in map(int, opt.get("--sizes", "0,1,2,4,8,16,32,64,128,256,512,1024,2048,4096,16384").split(",")) if k < n] + [n]
    nsh = int(opt.get("--shuffles", "5"))
    tag = opt.get("--tag", a[0].rsplit("/", 1)[-1])
    print("# pool %s: %d helpers; N = %d points per world; mean over %d seeded shuffles of: points certified never-closing over the first k helpers" % (tag, n, N, nsh))
    res = []
    for d in map(int, a[3].split(",")):
        W = PWorld(d)
        pts = qf = full = 0
        cnt = {k: [0, 0, 0] for k in sizes}
        for j in range(1, N + 1):
            if abs(d) > 1 and gcd(j, d) != 1:
                continue
            pts += 1
            (a0, a1), edges = edges_at(W, d, j, A, S, H, HS)
            qf += a0[0] != a1[0]
            if kconn(edges, a0, a1) > n:
                full += 1
                print("  FULL-POOL PHASE FIRE d=%d j=%d" % (d, j))
            for s in range(nsh):
                e2 = edges[:]
                random.Random(1000 * s + j).shuffle(e2)
                ks = (kfalse(e2, a0, a1), kconn(e2, a0, a1, CYC), kconn(e2, a0, a1))
                for k in sizes:
                    for i in range(3):
                        cnt[k][i] += k < ks[i]
        row = {"pool": tag, "d": d, "points": pts, "false_buyers": qf, "full_pool_phase_fires": full, "certified": {k: [x / nsh for x in cnt[k]] for k in sizes}}
        res.append(row)
        print("d=%d points %d, Q false %d, phase fires at full pool %d" % (d, pts, qf, full))
        print("   k     : " + " ".join("%6d" % k for k in sizes))
        for i, nm in enumerate(("truth", "cycle", "phase")):
            print("   %s : " % nm + " ".join("%6.1f" % (cnt[k][i] / nsh) for k in sizes))
        sys.stdout.flush()
    tp = sum(r["points"] for r in res)
    print("ALL WORLDS: %d points; share certified (truth / cycle / phase): " % tp + "; ".join(
        "k=%d: %.1f / %.1f / %.1f %%" % (k, *(100 * sum(r["certified"][k][i] for r in res) / tp for i in range(3))) for k in sizes))
    if "--json" in opt:
        json.dump(res, open(opt["--json"], "w"), indent=1)


if __name__ == "__main__":
    a, opt = sys.argv[2:], {}
    if sys.argv[1] == "never":
        never(a[0], a[1], parse_int(a[2]), parse_int(a[3]))
    else:
        while len(a) > 5:
            opt[a[-2]] = a[-1]
            a = a[:-2]
        pools_mode(a, opt)
