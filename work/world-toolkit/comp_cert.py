#!/usr/bin/env python3 -I
"""Component (grand-orbit) non-closure certificate vs the truth-value test (Dingus43, own code, exact integers).

usage: comp_cert.py POOL A S WORLDS N [--sizes 1,2,4,...] [--shuffles 5] [--tag NAME] [--json F]
  POOL    helper pool, affine forms f = X + Y t (first two tab-separated columns);  buyer B = A + S t
  WORLDS  comma list of odd d (3 does not divide d);  points t = j/d, j = 1..N, gcd(j, d) = 1 (d = -1: t = -j)

At a world point t0, every world integer n gets label(n) = the cycle its T_d-orbit enters.  Graph G(t0): vertices are the
cycles; one edge per helper f joining label(f(t0)) and label(9 f(t0) - 1).
  truth test N1(k): buyer arms have different labels and none of the first k helpers is false (an edge with two ends).
  component test A(k): buyer arms lie in different components of the graph of the first k helpers.
Soundness (paper, NOTE.md): either test firing means no cylinder containing t0 closes over those k helpers.  N1 => A.
A at the full used pool of a closed forest must never fire (sanity check; reported as VIOLATION if it does).
k_false / k_conn = least prefix length at which N1 / A stops firing; reported for file order and for seeded shuffles."""
import json
import random
import sys
from math import gcd
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from wt import World, read_pool, parse_int


def find(p, x):
    while p[x] != x:
        p[x] = p[p[x]]
        x = p[x]
    return x


def thresholds(edges, a0, a1):
    """(k_false, k_conn): 1-based prefix lengths; len+1 if never."""
    n = len(edges)
    kf = kc = n + 1
    p = {a0: a0, a1: a1}
    for i, (u, v) in enumerate(edges):
        if u == v:
            continue
        if kf > n:
            kf = i + 1
        for w in (u, v):
            if w not in p:
                p[w] = w
        ru, rv = find(p, u), find(p, v)
        if ru != rv:
            p[ru] = rv
            if find(p, a0) == find(p, a1):
                kc = i + 1
                break
    return kf, kc


def main():
    a = sys.argv[1:]
    opt = {}
    while len(a) > 5:
        opt[a[-2]] = a[-1]
        a = a[:-2]
    H = read_pool(a[0])
    A, S, N = parse_int(a[1]), parse_int(a[2]), int(a[4])
    worlds = [int(x) for x in a[3].split(",")]
    n = len(H)
    sizes = [int(x) for x in opt.get("--sizes", "1,2,4,8,16,32,64,128,256,512,1024,2048,4096").split(",")]
    sizes = [k for k in sizes if k < n] + [n]
    nsh = int(opt.get("--shuffles", "5"))
    tag = opt.get("--tag", a[0].rsplit("/", 1)[-1])
    res = []
    print("# pool %s: %d helpers; B = %d + %d t; N = %d points per world; %d shuffles (seeds 1..)" % (tag, n, A, S, N, nsh))
    print("# per size k: N1 = points where the truth test fires, A = points where the component test fires (file order | mean over shuffles)")
    for d in worlds:
        W = World(d)
        pts = fb = viol = 0
        ncyc = ncomp = 0
        fo = {k: [0, 0] for k in sizes}
        sh = {k: [0, 0] for k in sizes}
        falsefrac = 0.0
        for j in range(1, N + 1):
            if abs(d) > 1 and gcd(j, d) != 1:
                continue
            pts += 1
            nB = d * A + S * j
            a0, a1 = W.label(nB), W.label(9 * nB - d)
            if a0 == a1:
                continue
            fb += 1
            edges = []
            for X, Y in H:
                m = d * X + Y * j
                edges.append((W.label(m), W.label(9 * m - d)))
            falsefrac += sum(1 for u, v in edges if u != v) / n
            verts = {a0, a1}
            p = {a0: a0, a1: a1}
            for u, v in edges:
                for w in (u, v):
                    if w not in p:
                        p[w] = w
                        verts.add(w)
                ru, rv = find(p, u), find(p, v)
                if ru != rv:
                    p[ru] = rv
            ncyc += len(verts)
            ncomp += len({find(p, w) for w in verts})
            kf, kc = thresholds(edges, a0, a1)
            if kc > n:
                viol += 1
                print("  FULL-POOL FIRE d=%d j=%d labels %d / %d (A certifies: no cylinder containing t = %d/%d closes over this pool)" % (d, j, a0, a1, j, d))
            for k in sizes:
                fo[k][0] += k < kf
                fo[k][1] += k < kc
            for s in range(nsh):
                e2 = edges[:]
                random.Random(1000 * s + j).shuffle(e2)
                kf, kc = thresholds(e2, a0, a1)
                for k in sizes:
                    sh[k][0] += k < kf
                    sh[k][1] += k < kc
        row = {"pool": tag, "d": d, "points": pts, "false_buyers": fb, "full_pool_fires": viol,
               "mean_cycles": ncyc / fb if fb else 0, "mean_components": ncomp / fb if fb else 0,
               "mean_false_helper_share": falsefrac / fb if fb else 0,
               "file_order": {k: fo[k] for k in sizes}, "shuffled_mean": {k: [x / max(nsh, 1) for x in sh[k]] for k in sizes}}
        res.append(row)
        print("d=%d  points %d  false buyers %d  cycles seen/point %.1f  components at full pool %.2f  false helpers %.1f%%  A fires at full pool: %d"
              % (d, pts, fb, row["mean_cycles"], row["mean_components"], 100 * row["mean_false_helper_share"], viol))
        if fb:
            print("   k      : " + " ".join("%6d" % k for k in sizes))
            print("   N1 file: " + " ".join("%6d" % fo[k][0] for k in sizes))
            print("   A  file: " + " ".join("%6d" % fo[k][1] for k in sizes))
            if nsh:
                print("   N1 shuf: " + " ".join("%6.1f" % (sh[k][0] / nsh) for k in sizes))
                print("   A  shuf: " + " ".join("%6.1f" % (sh[k][1] / nsh) for k in sizes))
        sys.stdout.flush()
    if "--json" in opt:
        json.dump(res, open(opt["--json"], "w"), indent=1)


if __name__ == "__main__":
    main()
